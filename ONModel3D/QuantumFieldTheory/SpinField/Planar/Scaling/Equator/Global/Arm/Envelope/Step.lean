module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Envelope.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Local

/-! Allow the local price of a single step to depend linearly on the
largest arm up to twice the frame width. Take the tips narrow enough
that this contribution can be absorbed at the current radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Envelope

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Window.Pulse
open Window.Pulse.Tube (Box)
open Buffer
open Slot.Step.Jump (Bound BoundTo)

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {C D c d r l B b : ℝ}

def Local (S : Finset Sweep.Site → ℝ) (C D : ℝ) : Prop :=
  ∀ L > (0:ℝ), ∀ B, 0 ≤ B → Within S (2*L) B → BoundTo S (C*(1+B)) D L

theorem Local.tips (h : Local S C D) (hs : StripEntropy S b) (he : ExteriorMonotone S)
    (hC : 0 < C) (hD : 0 < D) (hr : 0 < r) (hl : 0 < l) (hu : l ≤ 1/64)
    (hc : 192*C*l ≤ 1) (hB : 0 ≤ B) (hw : Within S r B) :
    west S r l + east S r l ≤ 4*(12*C+36*b*D^2)*l + B/4 := by
  have h₀ : 2*(l*r) ≤ r := by
    linarith only [mul_le_mul_of_nonneg_right hu hr.le,hr]
  have hh := h (l*r) (mul_pos hl hr) B hB (fun s h₁ => hw s ⟨h₁.1,h₁.2.trans h₀⟩)
  refine (hh.pair_le hs.submod he hs.site (by positivity) hD hr hl hu le_rfl).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hc hB]

theorem Local.bounded (a : Local S C D) (hC : 0 < C) (hD : 0 < D)
    (h : Box S Λ R) (ht : TranslationInvariant S)
    (hc : 0 ≤ c) (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound Λ R ω c d)
    (hm : Small S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r > 0, excess S r (8*r) ≤ B := by
  let l := min (1/64) (1/(192*C))
  have hl : 0 < l := by unfold l; positivity
  have hu : l ≤ 1/64 := min_le_left ..
  have hp : 192*C*l ≤ 1 := (le_div_iff₀' (by positivity : 0 < 192*C)).mp (min_le_right ..)
  obtain ⟨K,hK⟩ := trial h ht hc hw hm hl (hu.trans (by norm_num))
  have hs := h.entropy ht
  apply close (C := K + 1/4 + 4*(12*C+36*S {0}*D^2)*l) hs
  filter_upwards [hK,eventually_gt_atTop (0:ℝ)] with r hr h₁ B hB hwithin
  have hx := (hr B hB hwithin).trans
    (add_le_add le_rfl (a.tips hs h.exterior hC hD h₁ hl hu hp hB hwithin))
  exact hx.trans_eq (by ring)

theorem Small.slit (hm : Small S) (a : Local S C D) (hC : 0 < C) (hD : 0 < D)
    (h : Box S Λ R) (ht : TranslationInvariant S)
    (hc : 0 ≤ c) (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound Λ R ω c d) : Slit S := by
  obtain ⟨B,hB,hB'⟩ := a.bounded hC hD h ht hc hw hm
  intro l hl hu η hη
  obtain ⟨e,he,he',hx⟩ := hm l hl hu (η/(1+B)) (by positivity)
  refine ⟨e,he,he',?_⟩
  filter_upwards [hx] with r hr
  exact (hr B hB (fun _ h₁ => hB' _ h₁.1)).trans_eq (div_mul_cancel₀ _ (by positivity))

theorem Local.fixed (a : Local S C D) (hC : 0 < C) (hD : 0 < D)
    (h : Box S Λ R) (ht : TranslationInvariant S)
    (hc : 0 ≤ c) (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound Λ R ω c d)
    (hm : Small S) : ∃ K : ℝ, 0 < K ∧ Bound S K D := by
  obtain ⟨B,hB,hB'⟩ := a.bounded hC hD h ht hc hw hm
  refine ⟨C*(1+B),by positivity,?_⟩
  intro F hf hF
  exact a F.R (hD.trans_le hF) B hB (fun _ hx => hB' _ hx.1) F hf hF le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Envelope
end
