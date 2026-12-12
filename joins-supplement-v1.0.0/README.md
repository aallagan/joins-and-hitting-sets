# Sharp Choice-Number Thresholds for Graph Joins and Quantitative Extremal Theory of Minimal Hitting Sets

Computational supplement, version 1.0.0 (2026-12-11).

Authors: Julian Allagan, Benkam Bobga Jr., Kevin Pereyra, Fidele F. Ngwane, and Shanzhen Gao.

## Reproduction
Requires a C compiler supporting C99 and Python 3 (standard library only). On Linux/macOS, run `sh reproduce.sh` from this directory. The script verifies archived checksums, compiles the C enumerator, runs both programs, and compares their output byte-for-byte with the archived logs. On Windows, use WSL or run the equivalent commands in a suitable shell.

- `join_enum.c`: exhaustive support-multiplicity enumeration and exact covering decisions for the ten cases in the manuscript's computational appendix.
- `verify_constructions.py`: verifies explicit constructions and selected small split-graph cases.
- `logs/`: reference outputs.
- `SHA256SUMS`: integrity manifest for the computational files.

The programs reproduce finite computational claims only; they do not formally verify the analytic theorems. Arithmetic is exact for the supplied cases; the C program is not a general-purpose arbitrary-size solver.

## Citation and release
Use `CITATION.cff` for author and title metadata. After depositing this archive, add the assigned Zenodo DOI to the citation metadata and manuscript data-availability statement. The authors should approve the software license before public release; no license is assigned here without authorization.
