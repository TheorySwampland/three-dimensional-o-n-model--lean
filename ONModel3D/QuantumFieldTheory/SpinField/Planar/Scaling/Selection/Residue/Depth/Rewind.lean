module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Arc
public import UniqueCFT.Analysis.Rigidity.Approx.Picard

/-! The fixed-position inverse step is a formal substitution tangent
to the identity. A Picard recursion gives the inverse without requiring
the drift to have positive radius of convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth

open MvPowerSeries UniqueCFT.Rigidity.Approx

variable {ι : Type} [Fintype ι] {F : ι → MvPowerSeries ι ℂ}

def Flat (F : ι → MvPowerSeries ι ℂ) : Prop :=
  ∀ i d, Finsupp.degree d < 2 → coeff d (F i) = 0

omit [Fintype ι] in
theorem flat (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0) : Flat F := by
  intro i d hh
  obtain h | h : d.degree = 0 ∨ d.degree = 1 := by omega
  · rw [(Finsupp.degree_eq_zero_iff _).mp h, coeff_zero_eq_constantCoeff_apply, hz]
  have hm : d ∈ Set.range (fun j : ι => Finsupp.single j 1) := by
    rw [Finsupp.range_single_one]
    exact h
  obtain ⟨j, rfl⟩ := hm
  simpa only [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add,
    Finsupp.zero_apply, Nat.cast_zero, mul_one] using hd i j

def forward (F : ι → MvPowerSeries ι ℂ) (i : ι) : MvPowerSeries ι ℂ := X i + F i

def backward (F : ι → MvPowerSeries ι ℂ) : ι → MvPowerSeries ι ℂ :=
  Picard.solution X (fun i => -F i)

def rewind (F : ι → MvPowerSeries ι ℂ) (n : ℕ) : MvPowerSeries ι ℂ → MvPowerSeries ι ℂ :=
  (subst (backward F))^[n]

namespace Flat

omit [Fintype ι] in
theorem neg (h : Flat F) : Flat (fun i => -F i) := by
  intro i d hd
  rw [map_neg, h _ _ hd, neg_zero]

omit [Fintype ι] in
theorem forward_zero (h : Flat F) (i : ι) : constantCoeff (forward F i) = 0 := by
  rw [forward, map_add, constantCoeff_X, zero_add]
  exact h i 0 (by simp)

theorem backward_zero (h : Flat F) (i : ι) : constantCoeff (backward F i) = 0 :=
  Picard.solution_zero constantCoeff_X h.neg i

theorem backward_eq (h : Flat F) (i : ι) :
    backward F i = X i - subst (backward F) (F i) := by
  have he : backward F i = X i + subst (backward F) (-F i) :=
    Picard.solution_eq constantCoeff_X h.neg i
  rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero h.backward_zero), map_neg,
    substAlgHom_apply, ← sub_eq_add_neg] at he
  exact he

theorem back_after_step (h : Flat F) (p : MvPowerSeries ι ℂ) :
    subst (backward F) (subst (forward F) p) = p := by
  have hh := hasSubst_of_constantCoeff_zero h.backward_zero
  have he (i : ι) : subst (backward F) (forward F i) = X i := by
    rw [forward, subst_add hh, subst_X hh, h.backward_eq, sub_add_cancel]
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero h.forward_zero) hh,
    funext he, subst_self]
  rfl

theorem step_after_back (h : Flat F) (p : MvPowerSeries ι ℂ) :
    subst (forward F) (subst (backward F) p) = p := by
  have ha := hasSubst_of_constantCoeff_zero h.forward_zero
  have hb := hasSubst_of_constantCoeff_zero h.backward_zero
  let z := fun i => subst (forward F) (backward F i)
  have hz (i) : constantCoeff (z i) = 0 :=
    constantCoeff_subst_eq_zero ha h.forward_zero (h.backward_zero i)
  have he (i) : z i = forward F i - subst z (F i) := by
    unfold z
    rw [h.backward_eq i, subst_sub ha, subst_X ha, subst_comp_subst_apply hb ha]
  have hs (n : ℕ) (i : ι) : Agree n (z i) (X i) := by
    induction n generalizing i with
    | zero => intro d hd; omega
    | succ n ih =>
      intro d hd
      have hu := Picard.subst_step (h i) hz constantCoeff_X ih d hd
      rw [subst_self, id_eq] at hu
      rw [he, forward, map_sub, map_add, hu, add_sub_cancel_right]
  have hx : z = X := by
    funext i
    ext d
    exact hs (d.degree+1) i d (Nat.lt_succ_self _)
  rw [subst_comp_subst_apply hb ha, show (fun i => subst (forward F) (backward F i)) = _
    from hx, subst_self]
  rfl

end Flat
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth
end
