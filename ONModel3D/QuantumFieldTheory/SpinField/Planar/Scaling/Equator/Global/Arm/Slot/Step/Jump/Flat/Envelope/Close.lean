module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Envelope.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Envelope.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Envelope.Source
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Eliminating the extra force from the weighted envelope

Use the rough estimate on the bounded initial range only. The small
coefficient in the reopening estimate controls all later radii. After
taking the historical supremum, one further dyadic supremum absorbs
this coefficient without any assumption on the arm price at infinity. -/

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

theorem historical (hs : StripEntropy S b) (he : ExteriorDecay S) (hk : 0 ≤ K)
    (hh : Step.HalfBound S K) (hrough : Rough S)
    (hv : ∀ r > (0:ℝ), 0 ≤ v r) (hm : MonotoneOn v (Ioi 0))
    (hC : 0 ≤ C) (hB : ∀ᶠ u : ℝ in atTop, ∀ H > (0:ℝ),
      u * (stripGap S u + Force.F S u H (u/4)) ≤
        C + 32 * Wedge.budget S u + (1/2) * v u) :
    ∃ A ≥ (0:ℝ), ∀ r > (0:ℝ),
      total S r ≤ A * (1+Wedge.budget S r) + (1/2) * v r := by
  obtain ⟨D,hD,hr⟩ := hrough
  obtain ⟨a,ha⟩ := eventually_atTop.1 hB
  let B := D * (1 + log (2+|a|))
  have hp : 0 ≤ B :=
    mul_nonneg hD (add_nonneg zero_le_one (log_nonneg (by linarith only [abs_nonneg a])))
  refine ⟨B+C+33,by positivity,fun r hr' => ?_⟩
  have hw := Wedge.budget_nonneg hs he hk hh r
  have hv' := hv r hr'
  have hu : cost S r ≤ B+C+32*Wedge.budget S r+(1/2)*v r := by
    refine cost_le hr' (by positivity) ?_
    intro u hu H hH
    rcases le_total a u with ha'|ha'
    · have hw' := Wedge.budget_mono hs he hk hh hu.1 hr' hu.2
      have hv'' := hm hu.1 hr' hu.2
      linarith only [ha u ha' H hH,hw',hv'',hp]
    have ht := log_le_log (add_pos two_pos hu.1) (add_le_add_right (ha'.trans (le_abs_self a)) 2)
    have hh' : u * (stripGap S u + Force.F S u H (u/4)) ≤ B :=
      (hr u hu.1 H hH).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) hD)
    linarith only [hh',hC,hw,hv']
  rw [total]
  linarith only [hu,mul_nonneg hp hw,mul_nonneg hC hw]

theorem close (hs : StripEntropy S b) (he : ExteriorDecay S) (hf : Inner.FlipInvariant S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (h : Box S Λ R) (hc : 0 ≤ c) (hd : 0 < d)
    (hS : ∀ᵐ ω ∂Sweep.law, Window.Pulse.Tube.Box.Bound Λ R ω c d)
    (hG : 0 ≤ G) (hgap : ∀ r > (0:ℝ), r * stripGap S r ≤ G)
    (hrough : Rough S) (hfin : FiniteWeight (total S))
    (hm : MonotoneOn (total S) (Ioi 0)) (hL : ∀ r > (0:ℝ), 0 ≤ total S r)
    (hC : 0 < C) (hb : Modulus S C (future (total S)))
    (ha : Absorbed S (future (total S))) :
    ∃ A > (0:ℝ), Modulus S A (future (Wedge.budget S)) := by
  have hv (r : ℝ) (hr : 0 < r) : 0 ≤ future (total S) r := (hL r hr).trans (hfin.le hr)
  obtain ⟨B,hB,hb'⟩ := feedback hs he hf hk hh h hc hd hS hG hgap hC hb ha hv (hfin.mono hm)
  obtain ⟨D,hD,hd'⟩ := historical hs he hk hh hrough hv (hfin.mono hm) hB hb'
  obtain ⟨hW,hv',_⟩ := budget_info hs he hk hh
  exact ⟨C*(1+2*D),by positivity,hb.transfer hs hC hv' (by positivity : 0 ≤ 2*D)
    (absorb hfin hW hD hd')⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Envelope
end
