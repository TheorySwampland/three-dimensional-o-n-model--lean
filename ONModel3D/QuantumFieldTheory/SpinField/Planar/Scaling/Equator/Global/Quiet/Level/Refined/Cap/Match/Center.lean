module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Match.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Nest.Sign
import Mathlib.Tactic.Linarith

/-! The difference of a sign-invariant reading from its vacuum
value pairs exactly with the centered even quarter vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Match

open Filter Real Set
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply expect_star_mul)
open Quarter (Pairs test)
open Cap.Row (self)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : VonNeumannAlgebra H} {Ω x a z : H} {Y : H →L[ℂ] H} {F : H → ℝ}
    {C k R : ℝ} {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}

open UniqueCFT.Geometry.Wedge (Motion conjugate mem_conjugate)
variable {U : Motion H}

theorem moved (h : Pairs u v x a 1) (hu : U Ω = Ω) (hb : conjugate U B = B) :
    Pairs u v (U x) (U a) 1 := by
  intro Y hy
  let Z := U.conjStarAlgEquiv.symm Y
  have hz : Z ∈ B := mem_conjugate.mp (show Y ∈ conjugate U B from hb.symm ▸ hy)
  have he : U.conjStarAlgEquiv Z = Y := U.conjStarAlgEquiv.apply_symm_apply _
  rw [← he,← Scalar.test_move u v u v hb hu hz,U.inner_map_map,← h Z hz,expect_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,U.symm_apply_apply,U.inner_map_map,expect_apply]

theorem centered (h : Pairs u v x a 1) (hx : ‖x‖ = 1)
    (hΩ : ‖Ω‖ = 1) (hu : U Ω = Ω) (hb : conjugate U B = B)
    (he : ∀ x a, ‖x‖ = 1 → Pairs u v x a 1 → F x = (⟪z,a⟫_ℂ).re)
    (hf : F (U x) = F x) : F x - F Ω = (⟪z,Scalar.center Ω U a⟫_ℂ).re := by
  have hv : Pairs u v Ω Ω 1 := fun W hW => by
    rw [Complex.ofReal_one,one_mul]
    exact Quarter.vacuum_pair u v hW
  have h₁ := he _ _ ((U.norm_map x).trans hx) (moved h hu hb)
  rw [hf] at h₁
  rw [Scalar.center_apply,Nest.weight h hx,one_smul,inner_sub_right,inner_smul_right,inner_add_right,
    show (2:ℂ)⁻¹ = (((2:ℝ)⁻¹:ℝ):ℂ) by simp,Complex.sub_re,Complex.re_ofReal_mul,Complex.add_re]
  linarith only [h₁,he _ _ hx h,he _ _ hΩ hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Match
end
