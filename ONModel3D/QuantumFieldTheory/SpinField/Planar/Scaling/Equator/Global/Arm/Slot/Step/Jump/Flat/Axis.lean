module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Straight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Front.Boundary
import Mathlib.Tactic.Ring

/-! # Rotating an averaged price to the horizontal axis

The coordinate along the band may change sign. This keeps the
coordinate normal to the band fixed while using only rotations and
translations, including for a frame with a south pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R e x y t u : ℝ} {F : Frame} {g : ℝ → ℝ}

variable {q : ℂ → ℂ} {X H G X' H' G' : Set ℂ}

theorem rigid_price (ht : TranslationInvariant S) (h : Front.Rigid q)
    (hx : Sweep.Window X) (hh : Sweep.Window H) (hg : Sweep.Window G)
    (hx' : Sweep.Window X') (hh' : Sweep.Window H') (hg' : Sweep.Window G')
    (ex : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ X ↔ q z ∈ X')
    (eh : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ H ↔ q z ∈ H')
    (eg : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ G ↔ q z ∈ G') :
    price S X H G = price S X' H' G' := by
  have ha := h.average ht (hx'.union hh') (hx.union hh)
    (show ∀ᵐ z ∂(volume : Measure ℂ), z ∈ X ∪ H ↔ q z ∈ X' ∪ H' from
      (ex.and eh).mono fun _ hz => or_congr hz.1 hz.2)
  have hb := h.average ht (hx'.union hg') (hx.union hg)
    (show ∀ᵐ z ∂(volume : Measure ℂ), z ∈ X ∪ G ↔ q z ∈ X' ∪ G' from
      (ex.and eg).mono fun _ hz => or_congr hz.1 hz.2)
  rw [price,price,ha,hb,h.average ht hh' hh eh,h.average ht hg' hg eg]

def axis (F : Frame) (z : ℂ) := Complex.mk (Front.sign F.d F.p * F.x z) (F.y z)

theorem axis_rigid (F : Frame) : Front.Rigid (axis F) := by
  refine ⟨Complex.mk (-(Front.sign F.d F.p * F.a)) (-F.b),?_⟩
  unfold axis Frame.x Frame.y
  cases F.p
  · refine ⟨1,fun z => ?_⟩
    cases F.d <;> apply Complex.ext <;>
      simp [Front.sign,rise,along] <;> ring
  refine ⟨-1,fun z => ?_⟩
  cases F.d <;> apply Complex.ext <;>
    simp [rotation_apply,Front.sign,rise,along] <;> ring

theorem axis_re (F : Frame) (z : ℂ) : |(axis F z).re| = |F.x z| := by
  simp only [axis,abs_mul,Front.abs_sign,one_mul]

theorem axis_im (F : Frame) (z : ℂ) : (axis F z).im = F.y z := rfl

theorem axis_room (F : Frame) (z : ℂ) :
    axis F z ∈ room (6*F.R/5) (4*F.R) ↔ z ∈ F.flatZone := by
  simp only [room,Frame.flatZone,mem_ofPred_eq,axis_re,axis_im]

theorem turn_room (F : Frame) (z : ℂ) :
    -axis F z ∈ room (6*F.R/5) (4*F.R) ↔ z ∈ F.flatZone := by
  simp only [room,Frame.flatZone,mem_ofPred_eq,Complex.neg_re,Complex.neg_im,abs_neg,
    axis_re,axis_im]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat
end
