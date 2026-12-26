module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot.Compare

/-! Lift scalar fields to the pendants. These formulas remove
all zero sources on the original lattice vertices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot

open Finset MeasureTheory Moderate
open Moderate.Coupling (Distinct)
open scoped InnerProductSpace

variable {T : Type} [Fintype T] [AddCommGroup T] [DecidableEq T] {N : ℕ+}
  {β s h : ℝ} {p : Site →+ T} {a b c d : Fin N}

omit [Fintype T] [AddCommGroup T] [DecidableEq T] in
theorem lift_nonneg {w : T → ℝ} (hw : ∀ i, 0 ≤ w i) (i : Vertex T) : 0 ≤ lift w i := by
  cases i
  exacts [le_rfl, hw _]

omit [Fintype T] [AddCommGroup T] [DecidableEq T] in
theorem u_nonneg (a : Fin N) (hh : 0 ≤ h) (i : Vertex T) : 0 ≤ u a h i a := by
  rw [u_axis]
  exact load_nonneg hh i

omit [Fintype T] [AddCommGroup T] [DecidableEq T] in
theorem u_le_lift (a : Fin N) {w : T → ℝ} (hw : ∀ i, h ≤ w i) (i : Vertex T) :
    u a h i a ≤ lift w i := by
  rw [u_axis]
  cases i
  exacts [le_rfl, hw _]

omit [AddCommGroup T] [DecidableEq T] in
theorem sum_u (a : Fin N) (h : ℝ) (F : Vertex T → ℝ) :
    (∑ k, u a h k a * F k) = h * ∑ i, F (.inr i) := by
  simp [u_axis, Fintype.sum_sum_type, load, Finset.mul_sum]

theorem f_eq_erase (β : ℝ) (p : Site →+ T) (a b : Fin N) (s h : ℝ) (c : Fin N)
    {S : Finset T} {i : T} (hi : i ∈ S) (ξ : S → ℝ) :
    f β p a b s h c S ξ = fun y =>
      f β p a b s h c (S.erase i) (Noise.project (erase_subset i S) ξ) y *
        ProbabilityTheory.gaussianPDFReal (y (.inr i) c) 1 (ξ ⟨i,hi⟩) :=
  funext (f_erase β p a b s h c hi ξ)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot
end
