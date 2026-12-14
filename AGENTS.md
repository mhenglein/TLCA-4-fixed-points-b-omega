# TLCA Problem 4

## Research and review

- Keep the original problem, the open-parameter result, chain equations and
  ordinary Böhm trees distinct. Check both directions of every equivalence.
  Separate weak conversion from forward reduction and full λ conversion.
- Compare changes with the preceding manuscript, the primary sources and the
  Lean statements. Preserve quantifiers, hypotheses, proof dependencies,
  counterexamples, negative results, historical qualifications and open
  questions. Credit prior authors. Distinguish replay, completion of an
  existing proof and extensions developed here. Never assume priority.
- Keep the pinned upstream code intact. Preserve exact axiom audits, input
  hashes, negative controls and fresh kernel replay. Do not admit proofs,
  introduce hidden assumptions or bypass a failing check. Explain any gap.
- Seek independent mathematical and Lean review. Have an independent reader
  check the revised paper for accuracy and readability. Record substantive
  findings and their resolution. Distinguish AI review from human review.
  Human peer review is deferred. Do not change authorship or claim endorsement.

## Permanent publication standard

Apply these rules to every main paper, companion, appendix and future revision.

- The editable LaTeX is authoritative. Keep the primary manuscript at
  [paper/tlca-4.tex](paper/tlca-4.tex), its [bibliography](paper/references.bib)
  alongside it and its [PDF](output/pdf/tlca-4.pdf) at the existing public URL.
  Preserve other public links, including the former draft address. Only one
  version of the paper should be maintained. Do not generate papers from Markdown.
- Use the standard single-column, 11 pt A4 `article` class with approximately
  3 cm margins, Latin Modern or Computer Modern text and matching mathematics.
  Use black text on white, justified paragraphs, natural indentation, ordinary
  page numbers, unobtrusive links and natural pagination. Avoid page quotas,
  forced breaks, decorative headings, boxes, banners and repeated disclosures.
- Use a conventional title, existing author, date and abstract. State the
  main result and its idea early. Use numbered sections and subsections,
  standard theorem and proof environments, aligned mathematics, automatic
  labels, cross-references and citations. Use BibTeX or equivalent. Prefer
  standard packages such as amsmath, amssymb, amsthm, mathtools, microtype,
  booktabs, hyperref and cleveref. Use LaTeX commands for mathematical symbols.
- Write precise academic English. Keep the argument intelligible without Lean.
  Include worked examples, historical context and limitations. Put implementation
  details, toolchains, assumptions, direct links to declarations and replay
  commands in a verification section or appendix. Preserve the author record,
  AI disclosure, attribution, licenses and review history.
- Ship all required bibliography, figures and local style files. Keep the
  [standalone LaTeX archive](output/tlca-4-source.zip) buildable without the
  repository. Adapt both build scripts if manuscript inputs change. Lead the
  README with the PDF, source, question, result, prior credit, contribution
  and limits. Include short build and verification commands. Update stale
  references in supporting notes and repository metadata.

## Checks and integration

1. Inspect branches, worktrees, untracked files and open work before editing.
   Coordinate with other writers. Preserve unrelated work and prior evidence.
   Use bounded resources and keep temporary builds inside ignored `work/`.
2. Run `python3 scripts/render.py` with Tectonic 0.17.0, then check the PDF
   with `python3 scripts/render.py --check`. Build from the isolated source
   archive too. Inspect every rendered page, glyphs, mathematics, references,
   link destinations and page transitions. Resolve overflows, missing glyphs,
   undefined citations and significant warnings. Never edit the PDF by hand.
3. Follow [the verification guide](STATE.md). Run both pinned Lean modes with
   `python3 scripts/verify.py all --compare` or the two equivalent CI jobs.
   Regenerate proof receipts only for reviewed changes to proof inputs.
   Track intended files, refresh the checksums and archives with
   `python3 scripts/package.py --write`, then run `python3 scripts/package.py`.
4. Check the final diff and rebuild from a clean checkout. When publication
   is authorized, keep source, archives and matching PDF together on public
   `main`. Verify the remote commit, files, downloads, links and both CI jobs.
   Rebuild the public source and compare with the public PDF before reporting
   completion. Record evidence and remaining limits in the repository.
   Do not submit externally, contact researchers or publish elsewhere without
   explicit authorization.

## Branch hygiene

Branch from current `origin/main` rather than stacking new branches on top of another unmerged worker branch. Keep branches short and flat: integrate small verified increments onto `main` frequently, or keep pushing consecutive steps of a speculative route to the same branch. If more than 5 unmerged worker branches accumulate, integrate and retire ready branches before opening new ones.

After integration into `main`, verify that the worker branch's HEAD is merged
(or its commits are fully incorporated), then delete the remote branch
immediately (`git push origin --delete <branch>`, or let GitHub delete it on PR
merge). When a stacked chain of branches is integrated or superseded by a newer
tip, retire the intermediate branches too so remote branch counts stay small.
Never delete a branch with unmerged commits or an active, unreleased owner
claim unless its contents have been explicitly archived or superseded.
