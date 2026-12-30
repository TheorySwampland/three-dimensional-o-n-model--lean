module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Area
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Ring

/-! The fixed round chart, with its absolute lattice scale and its
normalization of the two-point function. The density acquires one
volume Jacobian while the endpoint masses acquire none. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Critical NonGaussian Stress.Fixed

structure Chart where
  frame : Frame
  z : Site
  u : ℝ
  v : ℝ
  W : Point 2 → ℝ
  ω : Point 2 → ℝ
  scale : ℝ
  factor : ℝ

namespace Chart

variable (H : Chart)

def center := H.scale⁻¹ • H.frame.position H.z

def test (b : Point 2 → ℝ) (x : Point 2) := b (H.scale⁻¹ • x)

def value (b : Point 2 → ℝ) :=
  H.factor * H.frame.response H.u H.v H.z H.W H.ω (H.test b)

def kernel (q : Point 2) :=
  H.factor * H.scale ^ 3 *
    pairDensity H.frame H.u H.v H.z (H.frame.source H.W H.ω) H.ω (H.scale • q)

structure Regular : Prop where
  law : IsFreeBoundaryState betaChi H.frame.ν
  width : 0 < H.frame.ρ
  scalar : IsBoundedObservable H.frame.A
  window : Continuous H.W
  compact : HasCompactSupport H.W
  length : Continuous H.ω
  positive : 0 < H.scale

variable {H} {b ψ : Point 2 → ℝ}

theorem test_continuous (H : Chart) (hb : Continuous b) : Continuous (H.test b) :=
  hb.comp (continuous_id.const_smul H.scale⁻¹)

theorem Regular.subtract (h : H.Regular) (hb : Continuous b) (hψ : Continuous ψ)
    (h₀ : b 0 = 0) (h₁ : ψ 0 = 0) (h₂ : ψ H.center = 1) :
    H.value b = b H.center * H.value ψ + ∫ q, (b q - b H.center * ψ q) * H.kernel q := by
  let f := H.frame.source H.W H.ω
  let p := pairDensity H.frame H.u H.v H.z f H.ω
  let g (q : Point 2) := (b q - b H.center * ψ q) * p (H.scale • q)
  have he : ∫ x, (H.test b x - H.test b (H.frame.position H.z) * H.test ψ x) * p x =
      H.scale^3 * ∫ q, g q := by
    change _ = H.scale^3 • ∫ q, g q
    rw [← show Module.finrank ℝ (Point 2) = 3 by simp [Point],
      ← Measure.integral_comp_inv_smul_of_nonneg _ _ h.positive.le]
    simp only [g, test, center, smul_inv_smul₀ h.positive.ne']
  have hd : (∫ q, (b q - b H.center * ψ q) * H.kernel q) =
      H.factor * H.scale ^ 3 * ∫ q, g q := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun q => ?_)
    exact mul_left_comm _ _ _
  unfold value
  rw [hd, pair_subtract h.law h.width h.scalar h.window h.compact h.length
    (H.test_continuous hb) H.u H.v H.z (H.test_continuous hψ)
    (by simp [test, h₀]) (by simp [test, h₁]) h₂]
  change H.factor * (b H.center * _ +
    ∫ x, (H.test b x - H.test b (H.frame.position H.z) * H.test ψ x) * p x) = _
  rw [he]
  ring

end Chart


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
