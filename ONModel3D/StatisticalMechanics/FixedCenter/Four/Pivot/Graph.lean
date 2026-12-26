module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot.Definition

/-! Symmetric couplings and a single field on the pendants.
Keeping orientations in the definition of J allows loops and repeated
edges in the lattice quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot

open Finset MeasureTheory Moderate
open Moderate.Coupling (Distinct)
open scoped InnerProductSpace

variable {T : Type} [Fintype T] [AddCommGroup T] [DecidableEq T] {N : ℕ+}
  {β s h : ℝ} {p : Site →+ T} {a b c d : Fin N}

theorem J_symm (β : ℝ) (p : Site →+ T) (i j : Vertex T) : J β p i j = J β p j i :=
  sum_congr rfl fun _ _ => add_comm _ _

theorem J_nonneg (hβ : 0 ≤ β) (p : Site →+ T) (i j : Vertex T) : 0 ≤ J β p i j := by
  have hs (e : Bond T) : 0 ≤ strength β e := by
    cases e
    exacts [hβ, zero_le_one]
  refine sum_nonneg fun e _ => add_nonneg ?_ ?_ <;> split_ifs <;> first | exact le_rfl | exact hs _

theorem J_pendant (β : ℝ) (p : Site →+ T) (i : T) (j : Vertex T) :
    J β p (.inr i) j = if j = .inl i then 1 else 0 := by
  rw [J, Fintype.sum_sum_type]
  simp only [source, sink, strength, Sum.elim_inl, Sum.elim_inr, Sum.inl_ne_inr, false_and,
    and_false, ite_false, zero_add, sum_const_zero, Sum.inr.injEq]
  rw [sum_eq_single i]
  · simp [eq_comm]
  · intro k _ hk
    simp [hk]
  · simp

theorem J_sum (β : ℝ) (p : Site →+ T) (F : Vertex T → Vertex T → ℝ) :
    ∑ i, ∑ j, J β p i j * F i j =
      ∑ e : Bond T, strength β e * (F (source e) (sink p e) + F (sink p e) (source e)) := by
  simp only [J, Finset.sum_mul]
  have h (i j : Vertex T) (e : Bond T) :
      ((if source e = i ∧ sink p e = j then strength β e else 0) +
        (if source e = j ∧ sink p e = i then strength β e else 0)) * F i j =
      (if source e = i then (if sink p e = j then strength β e * F i j else 0) else 0) +
      (if sink p e = i then (if source e = j then strength β e * F i j else 0) else 0) := by
    by_cases h1 : source e = i <;> by_cases h2 : sink p e = i <;>
      simp [h1, h2, add_mul, ite_mul]
  simp only [h, sum_add_distrib, mul_add]
  have h1 (u v : Bond T → Vertex T) : (∑ i, ∑ j, ∑ e,
      if u e = i then (if v e = j then strength β e * F i j else 0) else 0) =
      ∑ e, strength β e * F (u e) (v e) := by
    simp_rw [Finset.sum_comm (β := ℝ) (s := (univ : Finset (Vertex T)))
      (t := (univ : Finset (Bond T)))]
    simp [Finset.sum_ite_irrel]
  rw [h1, h1]

omit [Fintype T] [AddCommGroup T] [DecidableEq T] in
theorem u_axis (a : Fin N) (h : ℝ) (i : Vertex T) : u a h i a = load h i := by
  simp [u]

omit [Fintype T] [AddCommGroup T] [DecidableEq T] in
theorem u_other (hab : a ≠ b) (h : ℝ) (i : Vertex T) : u a h i b = 0 := by
  simp [u, hab.symm]

omit [Fintype T] [AddCommGroup T] [DecidableEq T] in
theorem load_nonneg (hh : 0 ≤ h) (i : Vertex T) : 0 ≤ load h i := by
  cases i
  exacts [le_rfl, hh]

omit [Fintype T] [AddCommGroup T] [DecidableEq T] in
theorem u_norm (a : Fin N) (hh : 0 ≤ h) (hh' : h ≤ 1) (i : Vertex T) : ‖u a h i‖ ≤ 1 := by
  rw [u, norm_smul, Real.norm_eq_abs, abs_of_nonneg (load_nonneg hh i)]
  simp only [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]
  cases i
  exacts [zero_le_one, hh']

omit [Fintype T] [AddCommGroup T] [DecidableEq T] in
theorem B_psd (a b : Fin N) (hs : 0 ≤ s) (i : Vertex T) : (B a b s i).PosSemidef := by
  refine Matrix.PosSemidef.diagonal ?_
  intro k
  dsimp only [Pi.zero_apply]
  split_ifs
  · exact le_rfl
  · exact load_nonneg (mul_nonneg zero_le_two hs) _

omit [AddCommGroup T] [DecidableEq T] in
theorem sum_lift (w : T → ℝ) (F : Vertex T → ℝ) :
    (∑ i, lift w i * F i) = ∑ i, w i * F (.inr i) := by
  simp [lift, Fintype.sum_sum_type]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot
end
