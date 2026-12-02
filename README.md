# contextless-pts

A context-free ("contextless") presentation of Pure Type Systems and with
explicit conversion, following [Geuvers et al](https://arxiv.org/pdf/1009.2792)
and [Geuvers et al](https://doi.org/10.1016/j.entcs.2007.11.011): variables
carry their types as annotations instead of being looked up in a typing context,
equality judgments for conversion are explicitly constructed. Uses a locally
nameless representation.

## Building

Requires [ztactics](https://github.com/kwacken/ztactics-rocq) installed, mathcomp 2.x, and Hierarchy Builder.
