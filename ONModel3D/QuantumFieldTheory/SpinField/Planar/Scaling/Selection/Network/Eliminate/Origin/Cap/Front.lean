module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Front
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face.Base

/-! A distant upper-half-space observable pairs with the inner cap
through the conditional mean on its boundary plane. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap

open MeasureTheory NonGaussian StatisticalMechanics CenterPlane
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Stiffness.Markov (given level lower upper)
open Thermal.Exclusion.Delete.Exterior.Motion (WallCost)
open scoped InnerProductSpace

theorem front {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable}
    {R p : ℕ} {C : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (hw : WallCost C) (hC : 0 < C) (hr : 2 ≤ R) (hp : 8 * R < p)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box R : Set Site))
    (hY : IsBoundedObservable Y) (hy : DependsOn Y {x : Site | (p : ℤ) ≤ x 2}) :
    |∫ σ, X σ * Y σ ∂ν.toMeasure| ≤ (C * prediction X R) * Cube.l2 ν.toMeasure Y := by
  have hRp : R ≤ p := by omega
  have hx' : DependsOn X (lower 2 (p : ℤ)) := hx.mono fun _ hu =>
    (((PhaseDiagram.Pressure.box_mem_iff _ _).mp hu 2).2).trans (Int.ofNat_le.mpr hRp)
  have hmX := (measurable_observed hX.1 hx').stronglyMeasurable
  have hmY : StronglyMeasurable[observed 2 (upper 2 (p : ℤ))] Y :=
    (measurable_observed hY.1 hy).stronglyMeasurable
  let f := given ν (level 2 (p : ℤ)) X
  have hf : MemLp f 2 ν.toMeasure := (Face.bounded_memLp hX).condExp one_le_two
  have hY₂ : MemLp Y 2 ν.toMeasure := Face.bounded_memLp hY
  have hgiven : given ν (upper 2 (p : ℤ)) X =ᵐ[ν.toMeasure] f :=
    Stiffness.Markov.given_upper Threshold.betaChi_pos (Recovery.Plane.phase hν)
      2 (p : ℤ) (hX.integrable ν) hmX
  have hpull : (∫ σ, X σ * Y σ ∂ν.toMeasure) = ∫ σ, f σ * Y σ ∂ν.toMeasure :=
    (Stiffness.Markov.integral_mul_condExp (hX.integrable ν) hmY
      ((hX.mul hY).integrable ν)).trans
      (integral_congr_ae (hgiven.mono fun σ hσ => congrArg (· * Y σ) hσ))
  have hpair : (∫ σ, f σ * Y σ ∂ν.toMeasure) = ⟪hf.toLp f, hY₂.toLp Y⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hY₂.coeFn_toLp] with σ hσ hYσ
    rw [Real.inner_apply, hσ, hYσ, mul_comm]
  have hmirror : ‖hf.toLp f‖ = Stress.Fixed.Shell.mirror ν X p := by
    rw [← Cube.l2_eq_norm hf]
    exact (Face.mirror_mean hν hRp hX hx).symm
  have hfront := Stress.Fixed.Shell.mirror_le_prediction_bounded hν (by omega : 0 < R)
    hC (hw R hr) hX hx hp
  rw [hpull, hpair, Cube.l2_eq_norm hY₂]
  exact (abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_right (hmirror.trans_le hfront) (norm_nonneg _))
