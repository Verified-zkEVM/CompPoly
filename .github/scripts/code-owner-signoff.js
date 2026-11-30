// Code-owner sign-off for the `trusted-gates` job of .github/workflows/lean_action_ci.yml.
// The job calls it through actions/github-script from the base revision's checkout. A pull
// request therefore cannot change the rule that judges it.
//
// A sign-off is an approving review of the pull request's current head commit by a user whom
// the base revision's .github/CODEOWNERS lists, who is not a bot and did not write any of
// the change: not the PR author, and not an author, `Co-authored-by` co-author or committer
// of any of its commits. Two identities do not count as writing:
//
// - GitHub's `web-flow` user, which commits web edits and merges on a user's behalf (that
//   user is the commit's author and counts);
// - every identity of a merge commit that only brings in the base branch, such as the one
//   GitHub's "Update branch" button makes. `isBaseUpdate` below says which merges qualify.
//
// Identities come from GitHub, which maps a commit's author, co-authors and committer to
// users by their email addresses. An identity it cannot map, such as an agent's
// `Co-authored-by: Claude <noreply@anthropic.com>`, disqualifies every code owner whose
// login, public name or public email it matches, and is otherwise listed but ignored. Git
// identities are self-asserted. This rule therefore keeps code owners from approving their
// own work by accident, but it cannot stop one who disguises it.
'use strict';

const fs = require('fs');
const path = require('path');

const SHA = /^[0-9a-f]{40}$/;
// Git's empty tree: merges below read no .gitattributes from the pull request.
const EMPTY_TREE = '4b825dc642cb6eb9a060e54bf8d69288fbee4904';
const NOREPLY = /^(?:\d+\+)?([a-z0-9](?:[a-z0-9-]*[a-z0-9])?)@users\.noreply\.github\.com$/i;

const lower = (s) => (s ?? '').trim().toLowerCase();
const short = (sha) => sha.slice(0, 7);

// The users the CODEOWNERS file lists (teams cannot sign off), or null if there is none.
function readSigners(file) {
  if (!fs.existsSync(file)) return null;
  const signers = new Set();
  for (const line of fs.readFileSync(file, 'utf8').split('\n')) {
    for (const entry of line.replace(/#.*/, '').trim().split(/\s+/).slice(1)) {
      if (entry.startsWith('@') && !entry.includes('/')) signers.add(lower(entry.slice(1)));
    }
  }
  return signers;
}

// Fetches the full history of the base and head commits into a new bare repository. No
// working tree, hook, config or attribute of the pull request's checkout takes part.
async function fetchHistory(exec, context, base, head) {
  const dir = path.join(process.env.RUNNER_TEMP, 'signoff-history.git');
  const run = (args) => exec.getExecOutput('git', args, { ignoreReturnCode: true, silent: true });
  const git = (args) => run(['--git-dir', dir, '-c', `attr.tree=${EMPTY_TREE}`, ...args]);
  const must = async (result, what) => {
    const r = await result;
    if (r.exitCode !== 0) throw new Error(`${what} failed: ${r.stderr.trim()}`);
    return r.stdout;
  };
  await must(run(['init', '--bare', '--quiet', dir]), 'git init');
  const url = `${context.serverUrl}/${context.repo.owner}/${context.repo.repo}.git`;
  await must(
    git(['fetch', '--no-tags', '--quiet', url, `+${head}:refs/signoff/head`, `+${base}:refs/signoff/base`]),
    'Fetching the pull request history'
  );
  return { git, must };
}

// A merge commit only brings in the base branch when
// - it has exactly two parents, one a commit of this pull request and the other a commit of
//   the base branch (an ancestor of the base revision), and
// - its tree is the one git's own merge of those parents produces without conflicts.
// Then every file in it comes from the pull request or from the base branch, which has
// passed review, and its author added nothing. A merge that resolved conflicts or changed
// anything by hand produces a different tree, and its identities count as usual.
async function isBaseUpdate({ git, must }, commit, inPr) {
  if (commit.parents.length !== 2) return false;
  const prParents = commit.parents.filter((p) => inPr.has(p));
  const baseParents = commit.parents.filter((p) => !inPr.has(p));
  if (prParents.length !== 1 || baseParents.length !== 1) return false;
  const onBase = await git(['merge-base', '--is-ancestor', baseParents[0], 'refs/signoff/base']);
  if (onBase.exitCode !== 0) return false;
  const merged = await git(['merge-tree', '--write-tree', '--no-messages', ...commit.parents]);
  if (merged.exitCode !== 0) return false;
  const tree = await must(git(['rev-parse', `${commit.sha}^{tree}`]), 'git rev-parse');
  return merged.stdout.split('\n')[0].trim() === tree.trim();
}

// The author, co-authors and committer of each commit, as GitHub maps them to users.
async function commitIdentities(github, context, shas) {
  const out = [];
  for (let i = 0; i < shas.length; i += 50) {
    const batch = shas.slice(i, i + 50);
    const fields = batch.map((sha, j) => `
      c${j}: object(oid: "${sha}") {
        ... on Commit {
          oid
          authors(first: 100) { totalCount nodes { name email user { login } } }
          committer { name email user { login } }
        }
      }`).join('');
    const res = await github.graphql(
      `query($owner: String!, $repo: String!) { repository(owner: $owner, name: $repo) { ${fields} } }`,
      { owner: context.repo.owner, repo: context.repo.repo }
    );
    batch.forEach((sha, j) => {
      const c = res.repository[`c${j}`];
      if (!c || c.oid !== sha) throw new Error(`GitHub returned no commit ${sha}.`);
      if (c.authors.totalCount > c.authors.nodes.length) {
        throw new Error(`Commit ${sha} lists more authors than one query returns.`);
      }
      // GitHub lists the git author first, then the co-authors.
      const ids = c.authors.nodes.map((a, k) => ({
        role: k === 0 ? 'author' : 'co-author', sha, name: a.name, email: a.email, login: a.user?.login,
      }));
      const cm = c.committer;
      if (cm.user?.login !== 'web-flow') {
        ids.push({ role: 'committer', sha, name: cm.name, email: cm.email, login: cm.user?.login });
      }
      out.push(...ids);
    });
  }
  return out;
}

// Whether an identity GitHub could not map to a user may be the given code owner.
function mayBe(id, login, profile) {
  const email = lower(id.email);
  const name = lower(id.name);
  return email.split('@')[0] === login || name === login ||
    (lower(profile.email) !== '' && email === lower(profile.email)) ||
    (lower(profile.name) !== '' && name === lower(profile.name));
}

module.exports = async ({ github, context, core, exec, reason }) => {
  const pr = context.payload.pull_request;
  const why = `This pull request needs code-owner sign-off: ${reason}. A user listed in the ` +
    `base revision's .github/CODEOWNERS who wrote none of the change (not the PR author, nor ` +
    `an author, co-author or committer of its commits) approves the PR at its current head ` +
    `commit; then re-run this job.`;
  try {
    const signers = readSigners(path.join(process.env.GITHUB_WORKSPACE, 'base/.github/CODEOWNERS'));
    if (!signers) {
      core.setFailed(`${why} The base revision has no .github/CODEOWNERS.`);
      return;
    }
    const base = pr.base.sha;
    const head = pr.head.sha;
    if (!SHA.test(base) || !SHA.test(head)) throw new Error('Unexpected commit ids in the event.');

    // Each excluded login, with the first reason found.
    const excluded = new Map([[lower(pr.user.login), 'the PR author']]);
    const exclude = (login, because) => {
      if (!excluded.has(lower(login))) excluded.set(lower(login), because);
    };

    // The pull request's commits are those reachable from its head and not from its base.
    // Local history has no limit on their number, unlike the pull request commits API (250).
    const repo = await fetchHistory(exec, context, base, head);
    const lines = (await repo.must(
      repo.git(['rev-list', '--parents', 'refs/signoff/base..refs/signoff/head']),
      'git rev-list'
    )).split('\n').filter(Boolean);
    const commits = lines.map((l) => {
      const [sha, ...parents] = l.split(' ');
      return { sha, parents };
    });
    const inPr = new Set(commits.map((c) => c.sha));
    const updates = [];
    const written = [];
    for (const c of commits) {
      (await isBaseUpdate(repo, c, inPr) ? updates : written).push(c.sha);
    }

    const unmapped = [];
    for (const id of await commitIdentities(github, context, written)) {
      const login = id.login ?? id.email?.match(NOREPLY)?.[1];
      if (login) exclude(login, `${id.role} of ${short(id.sha)}`);
      else unmapped.push(id);
    }
    const unmatched = new Set(unmapped);
    for (const login of signers) {
      if (excluded.has(login) || unmapped.length === 0) continue;
      let profile = {};
      try {
        profile = (await github.rest.users.getByUsername({ username: login })).data;
      } catch (e) {
        if (e.status !== 404) throw e;
      }
      for (const id of unmapped.filter((u) => mayBe(u, login, profile))) {
        exclude(login, `possibly ${id.name} <${id.email}>, ${id.role} of ${short(id.sha)}`);
        unmatched.delete(id);
      }
    }

    const reviews = await github.paginate(github.rest.pulls.listReviews, {
      owner: context.repo.owner, repo: context.repo.repo, pull_number: pr.number, per_page: 100,
    });
    // Each user's latest review decides; a later "changes requested" withdraws an approval.
    const latest = new Map();
    for (const r of reviews) {
      if (r.user && r.state !== 'COMMENTED') latest.set(lower(r.user.login), r);
    }
    const ok = [...latest.values()].find((r) =>
      r.state === 'APPROVED' &&
      r.commit_id === head &&
      r.user.type !== 'Bot' &&
      signers.has(lower(r.user.login)) &&
      !excluded.has(lower(r.user.login))
    );

    const notes = [];
    if (updates.length) {
      notes.push(`Merge commits that only bring in the base branch, whose identities do not ` +
        `count: ${updates.map(short).join(', ')}.`);
    }
    if (unmatched.size) {
      notes.push(`Identities GitHub maps to no user and that match no code owner: ` +
        [...unmatched].map((u) => `${u.name} <${u.email}> (${u.role} of ${short(u.sha)})`).join('; ') + '.');
    }
    const owners = [...signers].filter((s) => excluded.has(s));
    if (owners.length) {
      notes.push(`Code owners who cannot sign off: ` +
        owners.map((s) => `${s} (${excluded.get(s)})`).join(', ') + '.');
    }
    const detail = notes.length ? ` ${notes.join(' ')}` : '';
    if (!ok) {
      core.setFailed(`${why} No such approval of ${head} was found.${detail}`);
    } else {
      core.notice(`Signed off by ${ok.user.login} at ${ok.submitted_at} on ${head}.${detail}`);
    }
  } catch (e) {
    core.setFailed(`${why} The check could not finish: ${e.message}`);
  }
};
