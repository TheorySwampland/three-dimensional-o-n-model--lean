module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Front.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Front.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Envelope
import Mathlib.Tactic.Linarith

/-! # The finite jump cost from the two straight endpoint readings

Only a lower estimate of the two end readings is used. The
derivation retains the full strip rate, the four boundary cones and
the finite-depth error until cancellation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R e x y t u : ℝ} {F : Frame} {g : ℝ → ℝ}

def Shortfall (S : Finset Sweep.Site → ℝ) (R A : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Measurable f →
    (∀ y ∈ Ioo 0 (4*R), |f y| ≤ 5*R/8) →
    (∃ c, ∀ y ∈ Ioo 0 R, f y = c) →
    (∃ c, ∀ y ∈ Ioo (3*R) (4*R), f y = c) →
    stripRate S (4*R) ≤ ends S R f + A/R

theorem Shortfall.center (h : Shortfall S R C) (hs : StripEntropy S b) (hR : 0 < R)
    (hg : Simple R e g) (he : e ≤ R/8) (ht : |t| ≤ e) :
    total S R g t (3*R/2) ≤ C/R := by
  have hd := h _ (measurable_profile R hg.measurable t)
    (fun y _ => profile_bound hg he ht y) (flat_left hR hg t) (flat_right hR hg t)
  linarith only [balance hs hR hg t,hd]

theorem Shortfall.price (h : Shortfall S F.R C) (hs : StripEntropy S b)
    (he : ExteriorMonotone S) (hf : Test F) :
    F.reading S ≤ (4*C + 24*excess S (2*F.R) (16*F.R))*(F.e/F.R) := by
  rw [show 4*C = 2*(2*C) by ring]
  refine price_le hs he hf fun t ht => ?_
  have ht' := (abs_lt.mpr ht).le
  have ht'' : |-t| ≤ F.e := by rwa [abs_neg]
  rw [two_mul C,add_div]
  exact add_le_add (h.center hs hf.width (simple hf) hf.thin ht')
    (h.center hs hf.width (simple hf).turn hf.thin ht'')

theorem local_of_ends (hs : StripEntropy S b) (he : ExteriorMonotone S)
    (h : ∀ R B : ℝ, 0 < R → D ≤ R → 0 ≤ B → Envelope.Within S (2*R) B →
      Shortfall S R (C*(1+B))) : Envelope.Local S (4*C+24) D := by
  intro L _ B hB hw F hf hd hl
  have hu : 2*F.R ≤ 2*L := mul_le_mul_of_nonneg_left hl zero_le_two
  have hv : Envelope.Within S (2*F.R) B :=
    fun _ hx => hw _ ⟨hx.1,hx.2.trans hu⟩
  have h₁ := (h F.R B hf.width hd hB hv).price hs he hf
  have h₂ := hv (2*F.R) ⟨mul_pos two_pos hf.width,le_rfl⟩
  rw [show 8*(2*F.R) = 16*F.R by ring] at h₂
  exact h₁.trans (mul_le_mul_of_nonneg_right
    (by linarith only [h₂]) (div_nonneg hf.positive.le hf.width.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front
end
