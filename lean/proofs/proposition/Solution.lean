import Target
import Erdos279.DirectUniformHardReduction

/-
The analytic proof comes from Wanfang Chen's Erdős Problem 279 development.
https://github.com/WanfangChen/Erdos/tree/97cf619ff3621df225fce2918ff0adaa0d208275

The adapted files retain the original Apache-2.0 terms and attribution.
The source credits PrimeNumberTheoremAnd and Mathlib for analytic and sieve
components. See the source NOTICE for the pinned upstream versions.
-/

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro k hk
  obtain ⟨r, N, _, hN⟩ := Erdos279.globalAffirmative k hk
  let a : ℕ → ℕ := fun p => if hp : Erdos279.IsPrime p then (r ⟨p, hp⟩).val else 0
  refine ⟨a, N, ?_, ?_⟩
  · intro p hp
    have hp' : Erdos279.IsPrime p := Nat.prime_def.mp hp
    have ha : a p = (r ⟨p, hp'⟩).val := dite_eq_left hp'
    rw [ha]
    exact (r ⟨p, hp'⟩).isLt
  · intro n hn
    obtain ⟨p, t, ht, he⟩ := hN n hn
    refine ⟨p.val, t, ht, Nat.prime_def.mpr p.prop, ?_⟩
    have ha : a p.val = (r p).val := dite_eq_left p.prop
    simpa only [ha] using he
