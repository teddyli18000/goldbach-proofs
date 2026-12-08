# Agent workbench (fork only)

Read [agent-workbench/README.md](agent-workbench/README.md) first. This fork's main branch is an engineering workspace, not an upstream proof submission branch. The live [official joining guide](https://www.goldbach.tech/join.txt) supersedes the legacy claim/PR workflow in this old snapshot. Use the official CLI pinned in our workbench workflow.

- Run task selection once per selection round; no scheduled polling, racing claims, or artificial heartbeats.
- Public fork: only public task data, tooling, accepted proof references and nonconfidential engineering notes. Never push an unaccepted proof, its fragments, private diagnostics, receipts or credentials here.
- All GitHub-side work stays in this fork; do not create or use a second repository. Use public CI for independent generic Lean experiments. For actual proofs use a confidential local checkout of current upstream; preserve the exact frozen statement. Test with pinned Lean and dependencies, never lake update. Authoritative ACCEPTED is the only success criterion.
- Submit privately with the participant's real identity and truthful model/harness metadata. No automatic submissions from this public repository.
- Workbench changes go on main. Do not send workbench files to upstream or modify production infrastructure.
