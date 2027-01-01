module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Row.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Projection.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interpolation eliminates the operator norm of the preparation.
The resulting estimate is linear in the geometric cost and in
the norm of the modular quarter vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Row

open Real UniqueCFT.Modular
open Refined.Blend (Affine Polynomial loss)
open Cap.Local (response)
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {Y : H →L[ℂ] H} {P : ℝ} {F : H → ℝ} {m : ℕ}

local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

def opposite (u : Cyclic M Ω) (v : Cyclic M.commutant Ω) :=
  quarter v (by rwa [VonNeumannAlgebra.commutant_commutant])

theorem weak (u : Cyclic M Ω) (v : Cyclic M.commutant Ω)
    (h : Affine M Ω F) (hΩ : ‖Ω‖ = 1) (hp : Polynomial M Ω F P m) (hP : 0 ≤ P) :
    Projection.Weak (opposite u v) (line h) (162*P) m := by
  refine ⟨by positivity,quarter_le _ _ hΩ,?_⟩
  intro s hs X b hb ht
  by_cases hz : X = 0
  · rw [hz,map_zero,abs_zero]
    unfold Projection.cost
    positivity
  have hx := norm_pos_iff.mpr hz
  let W := ‖X‖⁻¹ • X
  have hw : ‖W‖ ≤ 1 := by
    unfold W
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hx.le),inv_mul_cancel₀ hx.ne']
  have hg : Control M Ω W.val (‖X‖⁻¹*b) := by
    apply test_control u v
    intro Z hZ
    change ⟪opposite u v Z,opposite u v (‖X‖⁻¹ • X)⟫_ℝ ≤ _
    rw [map_smul,real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (ht Z hZ) (inv_nonneg.mpr hx.le)
  have he := price h hΩ W.property.1 W.property.2 hw hg (by positivity) hp hP hs
  change |line h (‖X‖⁻¹ • X)| ≤ _ at he
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hx),inv_mul_le_iff₀ hx] at he
  refine he.trans_eq ?_
  change _ = 162 * P * loss s m * _
  field_simp

theorem bound (u : Cyclic M Ω) (v : Cyclic M.commutant Ω)
    (h : Affine M Ω F) (hΩ : ‖Ω‖ = 1) (hp : Polynomial M Ω F P m) (hP : 0 ≤ P)
    (hy : Y ∈ M.commutant) (hs : star Y = Y) :
    |response F Ω (Y Ω)| ≤ (162*P*Projection.budget m) *
      ‖Quarter.test v (by rwa [VonNeumannAlgebra.commutant_commutant]) Y (π/2)‖ :=
  (weak u v h hΩ hp hP).bound ⟨_,hy,hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Row
