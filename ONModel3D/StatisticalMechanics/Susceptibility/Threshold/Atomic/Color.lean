module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Rotation
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Update
import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal

/-! A swap of the two internal axes commutes with the full ball
prediction and fixes the scalar observable. It therefore suffices to
estimate one magnetic coordinate. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic

open MeasureTheory QuantumFieldTheory.SpinField
open PhaseDiagram (rotateConfig rotate_resample)
open Synchronous (Reading)
open Projection (D P_vec vec predict_apply)
open Determinant (predict)
open Pairing (arm arm_apply)
open scoped InnerProductSpace

variable {ν : Projection.State} {X : Reading} {β : ℝ}

private theorem square (ν : Projection.State) (F : Reading) :
    ‖vec ν F‖^2 = ∫ σ, F σ * F σ ∂ν.toMeasure := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪ContinuousMap.toLp 2 ν.toMeasure ℝ F,ContinuousMap.toLp 2 ν.toMeasure ℝ F⟫_ℝ = _
  rw [ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply,star_trivial]

theorem rotated (hg : IsGibbsState β ν) (hs : Critical.IsSpinSymmetric ν)
    (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (F : Reading) (R : ℝ) :
    D ν (F.comp ⟨rotateConfig U,(rotateConfig U).continuous⟩) R = D ν F R := by
  let A := Planar.Scaling.Thermal.Bond.ball R
  let g : C(SpinConfiguration 2,SpinConfiguration 2) := ⟨rotateConfig U,(rotateConfig U).continuous⟩
  let G := predict β A F
  have he : predict β A (F.comp g) = G.comp g := by
    ext σ
    exact (predict_apply β A (F.comp g) σ).trans ((rotate_resample U β A F σ).symm.trans
      (predict_apply β A F (rotateConfig U σ)).symm)
  rw [D,D,P_vec hg,P_vec hg,he]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [square,square]
  exact hs.integral_rotate U (G.continuous.mul G.continuous)

theorem arm_color (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hx : Unit.Scalar X)
    (j : Fin 3) (s : ℕ) (b : Bool) (c : ℝ) (k : Fin 2) (R : ℝ) :
    D ν (arm ν X j s b c k) R = D ν (arm ν X j s b c 0) R := by
  let U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap k 0)
  have he : arm ν X j s b c k =
      (arm ν X j s b c 0).comp ⟨rotateConfig U,(rotateConfig U).continuous⟩ := by
    ext σ
    have ha (x : Site) : (rotateConfig U σ x).val 0 = (σ x).val k := by
      change (σ x).val (Equiv.swap k 0 0) = _
      rw [Equiv.swap_apply_right]
    have hb : X (rotateConfig U σ) = X σ := hx U.symm σ
    change arm ν X j s b c k σ = arm ν X j s b c 0 (rotateConfig U σ)
    rw [arm_apply,arm_apply,hb]
    let v : Site := Pi.single j (s:ℤ)
    let eval (z : Site → ℝ) := (X σ - c) * (if b then (1/2:ℝ) *
      (z v / Pairing.unit ν s - z (-v) / Pairing.unit ν s) else z v / Pairing.unit ν s)
    exact congrArg eval (funext ha).symm
  rw [he]
  exact rotated (NonGaussian.Threshold.state_of_free hν).gibbs
    (NonGaussian.Mesh.input_of_free hν).symmetric U _ _

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic
