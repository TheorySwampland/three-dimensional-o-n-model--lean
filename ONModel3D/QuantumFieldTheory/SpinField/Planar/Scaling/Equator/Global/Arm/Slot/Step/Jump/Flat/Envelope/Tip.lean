module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Opening.Tip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Envelope.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The logarithmic two-tip panel estimate controls the compact end of
the cut. The other end costs the integrated half-disk bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Envelope

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop.Variation
open Force
open Slot (charge)

open Window.Pulse.Tube (Box)

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {G c d b K : ℝ}

private theorem opened (h : Box S Λ R) (ht : TranslationInvariant S) (hc : 0 ≤ c)
    (hS : ∀ᵐ ω ∂Sweep.law, Window.Pulse.Tube.Box.Bound Λ R ω c d)
    (hs : StripEntropy S b)
    (hext : ExteriorDecay S) (hφ : Inner.FlipInvariant S) (hK : 0 ≤ K)
    (hh : Step.HalfBound S K) :
    ∃ C ≥ (0:ℝ), ∀ r > (0:ℝ), ∀ T H : ℝ, 2*r < T → 0 < H →
      r * F S T H (2*r) ≤ C * (1 + Real.log (2+r)) +
        2*r * Erase.tail S (r/2) := by
  obtain ⟨C,hC,ha⟩ := Opening.Tip.bound h ht hc hS
  refine ⟨C,hC,fun r hr T H hT hH => ?_⟩
  have he := Erase.deep hs hext hφ hK hh
    (show r/2 < T-r/2 by linarith) (half_pos hr)
    (show r/2 ≤ H+r/2 by linarith) hr
  apply le_of_forall_pos_le_add
  intro ε hε
  refine (lower hs hr T H).trans (le_of_tendsto (charge_limit hs T H hr) ?_)
  filter_upwards [he ε hε,eventually_gt_atTop r] with L hb hL
  rw [split_X hr hT,Slot.chain_left S (Force.window_tip r) (window_stem T r)
    (window_cutD T L) (window_cutZ H r L hr),add_assoc]
  exact add_le_add (tip_le hs.submod ht hr hT hL (ha r hr))
    ((stem_le hs.submod ht hr hT hL).trans hb)

theorem rough (hs : StripEntropy S b) (he : ExteriorDecay S) (hf : Inner.FlipInvariant S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (h : Box S Λ R) (hc : 0 ≤ c)
    (hS : ∀ᵐ ω ∂Sweep.law, Window.Pulse.Tube.Box.Bound Λ R ω c d)
    (hG : 0 ≤ G) (hgap : ∀ r > (0:ℝ), r * stripGap S r ≤ G) : Rough S := by
  obtain ⟨C,hC,ha⟩ := opened h hs.translate hc hS hs he hf hk hh
  obtain ⟨A,hA,hb⟩ := Wedge.growth hs he hk hh
  refine ⟨G + 8*C + 32*A,by positivity,fun u hu H hH => ?_⟩
  have h₁ := ha (u/8) (by positivity) u H (by linarith only [hu]) hH
  rw [show 2*(u/8) = u/4 by ring] at h₁
  have h₂ := (Wedge.budget_tail hs he hk hh (show 0 < u/8/2 by positivity)).trans
    ((Wedge.budget_mono hs he hk hh (show 0 < u/8/2 by positivity) hu
      (by linarith only [hu])).trans (hb u hu))
  have h₃ := Real.log_le_log (by positivity : 0 < 2+u/8)
    (show 2+u/8 ≤ 2+u by linarith only [hu])
  have h₄ := Real.log_nonneg (show 1 ≤ 2+u by linarith only [hu])
  linarith only [h₁,h₂,hgap u hu,mul_le_mul_of_nonneg_left h₃ hC,mul_nonneg hG h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Envelope
end
