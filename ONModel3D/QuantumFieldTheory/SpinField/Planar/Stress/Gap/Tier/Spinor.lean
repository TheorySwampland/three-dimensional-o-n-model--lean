module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Moment

/-! # Spin one half and the odd first moment

On either target polarization the two coordinate half turns add to
the negative of the face half turn, with the length factor √2.  The
linear Gaussian test therefore excludes the target directly, without
a decomposition of the other representations of the binary cubic group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

variable {W : Type} [AddCommGroup W] [Module ℝ W] {q : ℝ} {c : Part}

namespace Primary

variable (p : Primary 1 q W) {A : W}

theorem spinor_face (hA : Aligned p.J c A) :
    Real.sqrt 2 • p.C face A = -(p.C (basis 0) A + p.C (basis 1) A) := by
  rw [C_apply, p.spinorAction rfl]
  simp only [C_apply, hA.first, hA.second, hA.diagonal, map_smul, neg_smul, neg_add, map_neg]

theorem spinor_sum (hA : Aligned p.J c A) (x : Space) :
    Real.sqrt 2 * p.odd face A x =
      -(p.odd (basis 0) A x + p.odd (basis 1) A x) := by
  have he (y : Space) : Real.sqrt 2 * p.entry face A y =
      -(p.entry (basis 0) A y + p.entry (basis 1) A y) := by
    unfold entry
    rw [← smul_eq_mul, ← map_smul, p.spinor_face hA, map_neg, map_add]
  unfold odd
  rw [mul_sub, he, he]
  ring

theorem spinor_moment (hA : Aligned p.J c A) (hq : q < 2) {r : ℝ} (hr : 0 < r) :
    Real.sqrt 2 * moment r 1 face (p.odd face A) =
      -(moment r 1 face (p.odd (basis 0) A) + moment r 1 face (p.odd (basis 1) A)) := by
  have hi (i : Fin 3) := (p.odd_slice (by norm_num) (.coord i) A).moment_integrable hr
    (by norm_num; linarith : 2*q < 3 + (↑(1:ℕ) : ℝ)) face_unit
  unfold moment
  rw [← integral_const_mul, ← integral_add (hi 0) (hi 1), ← integral_neg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [mul_left_comm, p.spinor_sum hA]
  ring

end Primary

theorem Target.spinor (h : Target c 1 q) : 2 ≤ q := by
  obtain ⟨W,_,_,p,A,hA⟩ := h
  by_contra! hq
  have hn : 2*q < 3 + (↑(1:ℕ) : ℝ) := by norm_num; linarith
  have hp (a : Space) : Parity 1 (p.odd a A) := by
    intro t x
    simp [p.odd_parity]
  have h₀ := p.odd_slice (by norm_num) (.coord 0) A
  have h₁ := p.odd_slice (by norm_num) (.coord 1) A
  have hf := p.odd_slice (by norm_num) .diagonal A
  obtain ⟨R,hR,hr⟩ := ((h₀.moment_pos
    (p.odd_pos (by norm_num) hA.ne 0) hn (hp _)).and (eventually_gt_atTop (0:ℝ))).exists
  have hpos := sq_pos_of_pos hr
  have h₁' := h₁.moment_nonneg hpos hn (hp _)
  have hf' := hf.moment_nonneg hpos hn (hp _)
  have he := p.spinor_moment hA hq hpos
  rw [h₀.face_linear (b := basis 1) hpos (by linarith) (by norm_num [basis_inner]) rfl,
      h₁.face_linear (b := basis 0) hpos (by linarith) (by norm_num [basis_inner])
        (by rw [face, add_comm])] at he
  have hs : 0 < Real.sqrt 2 := by positivity
  exact (not_lt_of_ge (mul_nonneg hs.le hf')) (he.trans_lt
    (neg_neg_of_pos (add_pos_of_pos_of_nonneg
      (mul_pos (inv_pos.mpr hs) hR) (mul_nonneg (inv_pos.mpr hs).le h₁'))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
