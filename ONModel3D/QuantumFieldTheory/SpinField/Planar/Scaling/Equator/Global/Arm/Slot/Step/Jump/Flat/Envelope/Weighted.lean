module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Envelope.Feedback
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Envelope.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Wing.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A weighted square-root modulus

A single choice of upper height suffices for each wall advance. Use
the actual band height, sum the advances, and retain the historical
arm price separately from the discounted force estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Envelope

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop.Reverse.Bootstrap
open Loop.Variation
open Window.Pulse.Tube (Box)

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {b K c d C G κ r e : ℝ} {v f : ℝ → ℝ}

def RayBound (S : Finset Sweep.Site → ℝ) (C : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ A > (0:ℝ), ∀ H > (0:ℝ), ∀ k ∈ Ioc (0:ℝ) (1/100), ∀ ε > (0:ℝ),
    ∀ᶠ T in atTop, Incidence.W S T H 0 A (2*A) (Scale.Path.straight k) ≤
      C * √k * (1 + future f A) + ε

theorem RayBound.wing (h : RayBound S C f) (hr : 0 < r) (hp : 0 < e)
    (ht : e ≤ r/1000) : Pairing.Wing.Budget S r e C f := by
  intro A hA
  have ha : 0 < A := by linarith only [hr,hA]
  have hk : e/A ≤ 1/100 := (div_le_iff₀ ha).mpr (by linarith only [hA,ht])
  exact ⟨e,le_rfl,h A ha e hp _ ⟨div_pos hp ha,hk⟩⟩

theorem weighted (hs : StripEntropy S b) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (hex : ExteriorMonotone S)
    (hf : Inner.FlipInvariant S) (hG : 0 ≤ G)
    (hgap : ∀ r > (0:ℝ), r * stripGap S r ≤ G)
    (hfin : FiniteWeight f) (hm : MonotoneOn f (Ioi 0))
    (hL : ∀ r > (0:ℝ), 0 ≤ f r) (hv : ∀ r > (0:ℝ), Wedge.budget S r ≤ f r)
    (hC : 0 ≤ C) (hb : RayBound S C f) :
    ∃ A > (0:ℝ), Modulus S A (future f) := by
  refine ⟨100+2*(400*C)+4*G,by positivity,?_⟩
  intro r hr e hp ht
  have hB := Pairing.Wing.sum hs hex hr hp ht hfin hm hL hC (hb.wing hr hp ht)
  exact local_le hs he hk hh hex hf hG hgap (by positivity : 0 ≤ 400*C)
    hr hp ht hB ((hL r hr).trans (hfin.le hr)) ((hv r hr).trans (hfin.le hr))
    (hfin.mono hm hr (show 0 < 8*r/5 by positivity) (by linarith only [hr]))

theorem Modulus.transfer (h : Modulus S C f) (hs : StripEntropy S b) (hC : 0 < C)
    (hv : ∀ r > (0:ℝ), 0 ≤ v r) (hG : 0 ≤ G)
    (hu : ∀ r > (0:ℝ), f r ≤ G * (1+v r)) :
    Modulus S (C*(1+G)) v := by
  intro r hr e hp ht
  refine (h r hr e hp ht).trans (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _))
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have hz : 0 < 8*r/5 := by positivity
  linarith only [hu _ hz,hv _ hz,mul_nonneg hG (peak_nonneg hs hz)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Envelope
end
