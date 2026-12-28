module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Envelope.Step

/-! The straight step needs only one physical arm at twice the local
width. The same tests yield a uniform step price and the two aperture
errors used in the lattice arm limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Envelope

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Window.Pulse
open Window.Pulse.Tube (Box)
open Buffer
open Slot.Step (Frame)
open Slot.Step.Jump (Bound Test)

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {C D c d : ℝ}

theorem of_arm (hC : 0 ≤ C)
    (h : ∀ F : Frame, Test F → D ≤ F.R →
      F.reading S ≤ C*(1 + excess S (2*F.R) (16*F.R))*(F.e/F.R)) :
    Local S C D := by
  intro L _ B _ hw F hf hd hl
  have hv := hw (2*F.R) ⟨mul_pos two_pos hf.width,mul_le_mul_of_nonneg_left hl zero_le_two⟩
  rw [show 8*(2*F.R) = 16*F.R by ring] at hv
  exact (h F hf hd).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hv) hC)
      (div_nonneg hf.positive.le hf.width.le))

theorem Local.control (a : Local S C D) (hC : 0 < C) (hD : 0 < D)
    (h : Box S Λ R) (ht : TranslationInvariant S)
    (hc : 0 ≤ c) (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound Λ R ω c d)
    (hm : Small S) :
    ∃ K > (0:ℝ), Bound S K D ∧ Tips S ∧ Slit S ∧ Sublinear S := by
  obtain ⟨K,hK,hb⟩ := a.fixed hC hD h ht hc hw hm
  have h₁ := hb.tips h.submod h.exterior (h.site ht) hK hD
  have h₂ := hm.slit a hC hD h ht hc hw
  exact ⟨K,hK,hb,h₁,h₂,(coarse h.submod h.exterior h₁ h₂).sublinear (h.entropy ht) h hw hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Envelope
end
