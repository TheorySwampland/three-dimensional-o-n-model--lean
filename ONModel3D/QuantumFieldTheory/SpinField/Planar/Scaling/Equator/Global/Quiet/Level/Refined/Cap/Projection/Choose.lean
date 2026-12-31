module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Approximate nearest points in the image of a norm ball.
Only an infimum is used, so no closedness of the image in the
target Hilbert norm is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Projection

open Set
open scoped RealInnerProductSpace

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x y : H} {r R ε : ℝ} {T : E →ₗ[ℝ] H} {v : E}

theorem truncate (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1) (hr : 1 ≤ r) :
    ‖x-y‖^2 ≤ ‖x-r • y‖^2 := by
  have hi := real_inner_le_norm x y
  rw [hy,mul_one] at hi
  rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_of_nonneg (zero_le_one.trans hr),hy]
  linarith only [mul_nonneg (sub_nonneg.mpr hr)
    (show 0 ≤ r+1-2*⟪x,y⟫ by linarith only [hi,hx,hr])]

theorem unit (hv : ‖T v‖ ≤ 1) (w : E) : ∃ u : E,
    ‖u‖ ≤ ‖w‖ ∧ ‖T u‖ ≤ 1 ∧ ‖T v - T u‖^2 ≤ ‖T v - T w‖^2 := by
  rcases le_or_gt ‖T w‖ 1 with hw|hw
  · exact ⟨w,le_rfl,hw,le_rfl⟩
  have hp := zero_lt_one.trans hw
  let u := ‖T w‖⁻¹ • w
  have hu : ‖T u‖ = 1 := by
    unfold u
    rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      inv_mul_cancel₀ hp.ne']
  refine ⟨u,?_,hu.le,?_⟩
  · unfold u
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hw.le)
  refine (truncate hv hu hw.le).trans_eq ?_
  unfold u
  rw [map_smul,smul_inv_smul₀ hp.ne']

theorem choose (hv : ‖T v‖ ≤ 1) (hR : 0 ≤ R) (he : 0 < ε) :
    ∃ w : E, ‖w‖ ≤ R ∧ ‖T w‖ ≤ 1 ∧ ∀ z : E, ‖z‖ ≤ R →
      ‖T v - T w‖^2 ≤ ‖T v - T z‖^2 + ε := by
  let S := (fun z : E => ‖T v - T z‖^2) '' {z | ‖z‖ ≤ R}
  have hs : S.Nonempty := ⟨_,0,by simpa using hR,rfl⟩
  have hb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨z,_,rfl⟩
    exact sq_nonneg _
  obtain ⟨_,⟨z,hz,rfl⟩,hu⟩ := exists_lt_of_csInf_lt hs (lt_add_of_pos_right (sInf S) he)
  obtain ⟨w,hw,ht,hh⟩ := unit hv z
  exact ⟨w,hw.trans hz,ht,fun y hy =>
    hh.trans (hu.le.trans (add_le_add_left (csInf_le hb ⟨_,hy,rfl⟩) ε))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Projection
