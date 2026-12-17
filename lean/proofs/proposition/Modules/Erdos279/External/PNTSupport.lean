/-
Adapted from Wanfang Chen's Erdős Problem 279 development.
https://github.com/WanfangChen/Erdos/blob/97cf619ff3621df225fce2918ff0adaa0d208275/Erdos279/External/PNTSupport.lean
Apache-2.0. Ported to the pinned Lean4Human environment.
The upstream NOTICE credits the PrimeNumberTheoremAnd and Mathlib projects.
https://github.com/WanfangChen/Erdos/blob/97cf619ff3621df225fce2918ff0adaa0d208275/NOTICE.md
-/
import Mathlib.Algebra.Notation.Support

namespace Function

variable {α : Type*} [Zero α]

theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp

theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function
