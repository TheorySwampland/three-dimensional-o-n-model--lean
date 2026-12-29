module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Mixture.Code

/-! Integrated angular error controls the amount above a finite envelope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Mixture

open Split (Mask Core Base Outer Rim separate paste)
open CenterPlane (observed observed_le)
open scoped ENNReal

variable (S : Mask h)

variable {Y I : Type*} [MeasurableSpace Y] {ν : Measure Y} [Fintype I]

namespace Channel

variable (A : Channel ν) (b : Code ν I)

def error (y : Y) :=
  ∫ σ, |(A.report y).value σ - b.kernel y σ| ∂vacuum

theorem error_integrable [SFinite ν] : Integrable (A.error b) ν :=
  (A.joint.sub b.kernel_integrable).abs.integral_prod_left

theorem error_covers : ∀ᵐ y ∂ν, (A.report y).excess (b.height y) ≤ A.error b y := by
  filter_upwards [b.bound] with y hy
  exact (A.report y).excess_le _ (b.fiber_integrable y) hy.2

variable [SFinite ν] {M ε : ℝ}

def envelope (hc : (Fintype.card I:ℝ) ≤ M) (he : (∫ y, A.error b y ∂ν) ≤ ε) :
    Envelope A M ε where
  height := b.height
  error := A.error b
  integrable := b.height_integrable
  integrable_error := A.error_integrable b
  nonneg := b.bound.mono fun _ h => h.1
  covers := A.error_covers b
  budget := b.budget.trans hc
  small := he

theorem bound {S : Mask h} (hc : (Fintype.card I:ℝ) ≤ M)
    (he : (∫ y, A.error b y ∂ν) ≤ ε) (hs : Screen S A ε)
    {s : Set Angle} (hm : MeasurableSet[observed 2 (plane 0)] s)
    {δ : ℝ} (hd : 0 ≤ δ) (hr : ∀ σ, redraw S s σ ≤ δ) :
    vacuum.real s ≤ 3*ε + (2*Real.exp 1*δ)*M :=
  estimate hs (A.envelope b hc he) hm hd hr

end Channel
end Gibbs.Mixture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
