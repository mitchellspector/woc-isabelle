# Isabelle/ZF formalization of The Incompatibility of Infinite-Exponent Partition Relations with Well-Ordered Choice

Mitchell Spector · [Hexagon 2612.06433v3](https://hexagonmath.org/2612.06433v3)  
Source snapshot 5r1 · 29 December 2026 · Isabelle2026

Open [Results.html](Results.html) locally to browse the four lettered theorems A–D and 15 section-numbered results. Each entry links to the relevant theories and displays formal statements from the Isabelle audits. The manuscript is available separately at the versioned link above.

## Scope

The main result is that well-ordered choice implies the failure of ω → (ω)^ω over ZF. The development gives three proofs of Theorem A with WOC as the sole extra premise. The third derives an unbounded family in the model obtained by adjoining X = V_{ω₁+ω₁+1} to HOD and lifts it to the ambient universe. Proposition 6.3 is proved by ordinal definability in this model. The sources also contain a separate proof of Proposition 6.3 using ordered covers.

Formal counterparts of all 19 labelled results are checked. Some proofs differ from the published arguments. For instance, Lemma 4.1 follows the alternative after Lemma 5.5. Theorem D uses infinitary terms for the Boolean algebra. The guide records the main differences. The formalization leaves some unnumbered arguments and applications, as well as the separate direct proof in the appendix, for further work.

Models are represented by class predicates. Theorems C and D give the relevant forcing conclusions for every indicated generic filter in an ambient universe. For the second assertion of C a single ground V determines all the parameters. A separate existence result adds an external countability hypothesis. The Results guide and the source statements specify these conventions.

## Replay

Install Isabelle2026 separately and extract the archive. On a Mac with the app in Applications and the folder in Downloads, run

    sh "$HOME/Downloads/WOC_Isabelle_5r1_Source/build.sh"

On other installations, run the following from the extracted directory, substituting the full path to the Isabelle2026 executable if it is not on PATH.

    ISABELLE_BIN=/path/to/Isabelle2026/bin/isabelle sh build.sh

The default build forces a full replay, including Pure and ZF, with full proof recording and a dedicated Isabelle cache. The three project sessions are WOC, WOC_Supplements and WOC_Stage5. Look for exit status zero and the final SUCCESS line. For later runs, the optional argument --incremental allows reuse of current sessions in this cache. Standard libraries built along with ZF include AC and ZFC. The project audits check that these theories are absent from the proof ancestry, that the nondefinition axioms checked are in the ZF base, and that the inspected proofs contain no proof oracles.

To check the file manifest from this directory, run `shasum -a 256 -c SHA256SUMS.txt` on macOS or `sha256sum -c SHA256SUMS.txt` on Linux.

## Reading the development

- [Statements.thy](WOC_Stage4/WOC_Isabelle/Statements.thy) gives definitions and the original formal statements. [Tests.thy](WOC_Stage4/WOC_Isabelle/Tests.thy) exercises the definitions on examples.
- [WOC_Check.thy](WOC_Stage4/WOC_Supplements/WOC_Check.thy) checks the base development and displays an expanded main theorem. [WOC_Supplement_Check.thy](WOC_Stage4/WOC_Supplements/WOC_Supplement_Check.thy) checks the supplements.
- [Third_Proof.thy](WOC_Stage5/Third_Proof.thy) discharges the earlier conditional lift in WOC_Lift.thy. [Common_Ground.thy](WOC_Stage5/Common_Ground.thy) proves the joint statement for C. [Stage5_Check.thy](WOC_Stage5/Stage5_Check.thy) checks dependencies and premises, including the exact match to the lifting premise.
- [Build.txt](Evidence/Build.txt), [Parent.txt](Evidence/Parent.txt) and [Stage5.txt](Evidence/Stage5.txt) are the Linux build output and selected audit reports. Machine identifiers and local paths have been abbreviated. The project author also reported a successful replay of the same sources and launcher on Apple silicon with Isabelle2026. The prose and guide describe the formalization. The authoritative statements and proofs are in the theory files.

## Project and use of AI

Mitchell Spector initiated and directed the research, supplied the single-session ROOT correction for WOC, and ran the macOS replay. The paper records the mathematical collaboration and use of AI in developing and checking the arguments.

Claude Opus 5.6 produced the 40 theory files in WOC_Stage4/WOC_Isabelle, including the ordered-cover proof of Proposition 6.3. ChatGPT produced the eight files in WOC_Stage4/WOC_Supplements and the 24 files in WOC_Stage5, adapting parts of the earlier development where indicated. ChatGPT also prepared the launcher, additional proof audits, release documentation and Linux replay. Isabelle2026 checked the formal proofs.

This distribution preserves all 72 theory files, the three ROOT files and build.sh byte for byte from Stage 5 replay revision 1. It omits internal handoff material and the separate manuscript source. Its file manifest covers every distributed file except the manifest itself.
