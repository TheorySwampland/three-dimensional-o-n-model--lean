module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Slot
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Limit

/-! Polarization of a table: a product of labels is an alternating sum of the powers of
their partial sums. The partial sums of nonnegative windows are nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle

open Finset MeasureTheory
open Duration (Window window windowed spread windowed_re window_add window_smul continuous_window
  continuous_spread)
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The alternating sum over the sets containing all values of a map. -/
private theorem alternating {R : Type*} [CommRing R] (φ : ι → ι) (c : R) :
    ∑ S : Finset ι, (-1) ^ #S * (if ∀ i, φ i ∈ S then c else 0) =
      if φ.Bijective then (-1) ^ Fintype.card ι * c else 0 := by
  split_ifs with hφ
  · rw [sum_eq_single univ (fun S _ hS => ?_) (by simp)]
    · simp [card_univ]
    · obtain ⟨k, hk⟩ : ∃ k, k ∉ S := by
        by_contra! h
        exact hS (eq_univ_of_forall h)
      obtain ⟨i, rfl⟩ := hφ.2 k
      rw [ite_eq_right fun h => hk (h i), mul_zero]
  · have hs : ¬ φ.Surjective := fun h => hφ ⟨Finite.injective_iff_surjective.mpr h, h⟩
    rw [Function.Surjective] at hs
    push Not at hs
    obtain ⟨k, hk⟩ := hs
    rw [← powerset_univ, ← insert_erase (mem_univ k), sum_powerset_insert (notMem_erase k _),
      ← sum_add_distrib]
    refine sum_eq_zero fun S hS => ?_
    have hkS : k ∉ S := fun h => notMem_erase k _ (mem_powerset.mp hS h)
    have he : (∀ i, φ i ∈ insert k S) ↔ ∀ i, φ i ∈ S :=
      forall_congr' fun i => by simp [mem_insert, hk i]
    simp only [he, card_insert_of_notMem hkS, pow_succ]
    ring

theorem polar {R : Type*} [CommRing R] (w : ι → R) :
    ∑ S : Finset ι, (-1) ^ #S * (∑ k ∈ S, w k) ^ Fintype.card ι =
      (-1) ^ Fintype.card ι * (Fintype.card ι).factorial * ∏ k, w k := by
  have h1 (S : Finset ι) : (∑ k ∈ S, w k) ^ Fintype.card ι =
      ∑ φ : ι → ι, if ∀ i, φ i ∈ S then ∏ i, w (φ i) else 0 := by
    rw [← card_univ, ← prod_const, prod_univ_sum, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext φ
    simp [Fintype.mem_piFinset]
  simp only [h1, mul_sum]
  rw [sum_comm]
  simp only [alternating]
  have h2 (φ : ι → ι) : (if φ.Bijective then (-1) ^ Fintype.card ι * ∏ i, w (φ i) else 0) =
      if φ.Bijective then (-1) ^ Fintype.card ι * ∏ i, w i else 0 := by
    split_ifs with h
    · rw [h.prod_comp]
    · rfl
  simp only [h2]
  have h3 : #(univ.filter fun φ : ι → ι => φ.Bijective) = (Fintype.card ι).factorial := by
    rw [← Fintype.card_subtype, ← Fintype.card_perm]
    exact Fintype.card_congr ⟨fun φ => Equiv.ofBijective φ.1 φ.2, fun e => ⟨e, e.bijective⟩,
      fun _ => rfl, fun _ => Equiv.ext fun _ => rfl⟩
  rw [← sum_filter, sum_const, h3, nsmul_eq_mul]
  ring

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

omit [Fintype ι] in
theorem window_sum (P : ι → Window) (S : Finset ι) (σ : SpinConfiguration N) :
    window i j (∑ k ∈ S, P k) σ = ∑ k ∈ S, window i j (P k) σ := by
  induction S using Finset.induction_on with
  | empty => simp [window]
  | insert a S ha ih => rw [sum_insert ha, sum_insert ha, window_add, ih]

theorem windowed_swap (P M : Multiset Window) : windowed i j ν P M = windowed i j ν M P := by
  rw [windowed_re, windowed_re]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have h : spread i j M P σ = conj (spread i j P M σ) := by
    simp only [spread, map_mul, map_multiset_prod, Multiset.map_map, Function.comp_def,
      Complex.conj_conj]
    rw [mul_comm]
  dsimp only
  rw [h, Complex.conj_re]

theorem windowed_polar (P : ι → Window) (M : Multiset Window) :
    ∑ S : Finset ι, (-1 : ℝ) ^ #S *
        windowed i j ν (.replicate (Fintype.card ι) (∑ k ∈ S, P k)) M =
      (-1) ^ Fintype.card ι * (Fintype.card ι).factorial * windowed i j ν (univ.val.map P) M := by
  have hi (Q : Multiset Window) : Integrable (fun σ => (spread i j Q M σ).re) ν.toMeasure :=
    (Complex.continuous_re.comp (continuous_spread i j Q M)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [windowed_re, ← integral_const_mul]
  rw [← integral_finsetSum _ fun S _ => (hi _).const_mul _]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have h := congrArg (fun z : ℂ => (z * (M.map fun w => conj (window i j w σ)).prod).re)
    (polar fun k => window i j (P k) σ)
  dsimp only at h ⊢
  rw [sum_mul, Complex.re_sum] at h
  have e1 (S : Finset ι) : ((-1 : ℂ) ^ #S * (∑ k ∈ S, window i j (P k) σ) ^ Fintype.card ι *
      (M.map fun w => conj (window i j w σ)).prod).re =
      (-1 : ℝ) ^ #S * (spread i j (.replicate (Fintype.card ι) (∑ k ∈ S, P k)) M σ).re := by
    rw [← Complex.re_ofReal_mul, spread, Multiset.map_replicate, Multiset.prod_replicate, window_sum]
    push_cast
    rw [mul_assoc]
  simp only [e1] at h
  rw [h, ← Complex.re_ofReal_mul, spread, Multiset.map_map]
  push_cast
  rw [mul_assoc]
  rfl

/-- A bound of the powers of all partial sums bounds the table. -/
theorem polar_le (P : ι → Window) (M : Multiset Window) {B : ℝ}
    (hB : ∀ S : Finset ι, |windowed i j ν (.replicate (Fintype.card ι) (∑ k ∈ S, P k)) M| ≤ B) :
    |windowed i j ν (univ.val.map P) M| ≤ 2 ^ Fintype.card ι * B := by
  have h := congrArg abs (windowed_polar (i := i) (j := j) (ν := ν) P M)
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast] at h
  have h1 : (1:ℝ) ≤ (Fintype.card ι).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  refine (le_mul_of_one_le_left (abs_nonneg _) h1).trans (h.symm.le.trans ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _S : Finset ι, B := sum_le_sum fun S _ => by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hB S
    _ = _ := by simp [Fintype.card_finset]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle
end
