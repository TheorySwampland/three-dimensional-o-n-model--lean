module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Mixture.Channel

/-! An integrable envelope over an arbitrary output space
replaces any dependence on the number of outcomes. -/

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

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]

namespace Channel

variable (A : Channel ν) {M ε : ℝ}

def price (y : Y) := ((A.report y).information S).toReal

structure Screen (S : Mask h) (A : Channel ν) (ε : ℝ) : Prop where
  finite : ∀ᵐ y ∂ν, (A.report y).information S ≠ ∞
  integrable : Integrable (A.price S) ν
  small : (∫ y, A.price S y ∂ν) ≤ ε

structure Envelope (A : Channel ν) (M ε : ℝ) where
  height : Y → ℝ
  error : Y → ℝ
  integrable : Integrable height ν
  integrable_error : Integrable error ν
  nonneg : 0 ≤ᵐ[ν] height
  covers : ∀ᵐ y ∂ν, (A.report y).excess (height y) ≤ error y
  budget : (∫ y, height y ∂ν) ≤ M
  small : (∫ y, error y ∂ν) ≤ ε

theorem estimate {S : Mask h} {A : Channel ν} (hc : Screen S A ε) (b : Envelope A M ε)
    {s : Set Angle} (hs : MeasurableSet[observed 2 (plane 0)] s)
    {δ : ℝ} (hd : 0 ≤ δ) (hr : ∀ σ, redraw S s σ ≤ δ) :
    vacuum.real s ≤ 3*ε + (2*Real.exp 1*δ)*M := by
  obtain ⟨hi,he⟩ := A.recover hs.1
  let c := 2*Real.exp 1*δ
  have hp : 0 ≤ c := by unfold c; positivity
  have h₁ := b.integrable_error.const_mul 2
  have h₂ := b.integrable.const_mul c
  have hb : vacuum.real s ≤ ∫ y, 2*b.error y + A.price S y + c*b.height y ∂ν := by
    rw [← he]
    refine integral_mono_ae hi ((h₁.add hc.integrable).add h₂) ?_
    filter_upwards [hc.finite,b.nonneg,b.covers] with y hy ht hu
    exact ((A.report y).estimate S hs ht hy hd hr).trans
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hu zero_le_two) le_rfl) le_rfl)
  rw [integral_add (f := fun y => 2*b.error y + A.price S y) (h₁.add hc.integrable) h₂,integral_add h₁ hc.integrable,
    integral_const_mul,integral_const_mul] at hb
  exact hb.trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left b.small zero_le_two)
    hc.small) (mul_le_mul_of_nonneg_left b.budget hp)).trans_eq (by unfold c; ring))

end Channel
end Gibbs.Mixture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
