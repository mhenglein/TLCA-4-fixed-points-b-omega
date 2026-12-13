# TLCA 4 and the follow-up question

[Richard Statman's statement](https://tlca.di.unito.it/opltlca/opltlcasu11.html)
attributes the question to Raymond Smullyan. Application associates to the left.
The only atoms of a candidate are B and ω. A fresh variable x tests the equation.
B f g a contracts to f (g a). Both ω and Imamura's M contract on a to a a.
Allowing I, with I a contracting to a, enlarges the basis.

Is there a closed candidate Y such that Y x and x (Y x) are convertible?
Use compatible contractions anywhere in a finite application tree. Weak
conversion permits both directions. Directed unfolding permits only forward
steps. Test also the ordinary lambda translations with full β and βη conversion,
including steps under binders.

## Verification route

1. Replay Google DeepMind's proof of Imamura's Theorem 3.1 and Corollary 3.7
   at the pinned revisions. Check the definitions and the case of positive powers.
2. Independently replay Zhiyang Chen's closed-term theorem on its original toolchain.
   Check Church-Rosser, the treatment of η and the allowed leaves.
3. Formalize the open case in Chen's syntax. Prove that the two lambda encodings
   agree on the operations used in conversions. Apply the result to the literal
   proposition left as a definition in the first development.
4. Test the boundary with arbitrary strings of variable heads. If the input x
   occurs in the string, send other names to I. If it does not, construct a
   witness by choosing a fixed point of composition with the string.
5. Check the weak and lambda statements, positive examples and exact axiom sets
   from fresh build outputs. Seek independent mathematical and Lean review.

## Follow-up

Formalize the infinite Böhm tree of Statman’s example, including the exact branches and the scope of the root binder. Run both pinned verification modes automatically on the private GitHub repository and check the results against the saved receipts. Human review comes later.

No claim of publication, priority or human review.
