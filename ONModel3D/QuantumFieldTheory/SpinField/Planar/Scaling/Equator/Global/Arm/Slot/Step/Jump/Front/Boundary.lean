module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Front.Placement
public import UniqueCFT.Entropy.Loop.Corner.StripRate
import Mathlib.Tactic.Linarith

/-! # No contribution from the horizontal levels of the profile

A single jump takes only two values. Consequently the three
possible equality conventions affect only six horizontal lines.
The lattice average is insensitive to all of them. -/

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

theorem avoid_im (c : ℝ) : ∀ᵐ z ∂(volume : Measure ℂ), z.im ≠ c := by
  have hp : QuasiMeasurePreserving Complex.im volume volume :=
    Measure.quasiMeasurePreserving_snd.comp
      Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving
  have h : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by
    rw [ae_iff]
    simp
  exact hp.ae h

theorem avoid (F : Frame) (c : ℝ) : ∀ᵐ z ∂(volume : Measure ℂ), F.y z ≠ c := by
  filter_upwards [avoid_im (c+F.b),avoid_im (-(c+F.b))] with z hz hz'
  unfold Frame.y
  cases F.p <;> simp only [rise] <;> intro h
  · exact hz (by linarith only [h])
  exact hz' (by linarith only [h])

def Safe (F : Frame) (z : ℂ) :=
  F.y z ≠ F.graph (F.x z) ∧ F.y z ≠ F.graph (F.x z) - F.e ∧
    F.y z ≠ F.graph (F.x z) + F.e

theorem safe (h : Test F) : ∀ᵐ z ∂(volume : Measure ℂ), Safe F z := by
  obtain ⟨s,_,hg⟩ := h.graph
  filter_upwards [avoid F 0,avoid F (0-F.e),avoid F (0+F.e),
    avoid F s,avoid F (s-F.e),avoid F (s+F.e)] with z h₀ h₁ h₂ h₃ h₄ h₅
  rw [Safe,hg]
  split
  · exact ⟨h₀,h₁,h₂⟩
  exact ⟨h₃,h₄,h₅⟩

def sectionCost (S : Finset Sweep.Site → ℝ) (R : ℝ) (g : ℝ → ℝ) (t u : ℝ) :=
  Flux.cost S (2*R) (u+1) u (lane R g t)

def change (S : Finset Sweep.Site → ℝ) (R e : ℝ) (g : ℝ → ℝ) (u : ℝ) :=
  sectionCost S R g e u - sectionCost S R g (-e) u

theorem window_cut (R : ℝ) (hg : Measurable g) (t u : ℝ) :
    Sweep.Window (lane R g t ∩ Flux.slab (2*R) (u+1) u) :=
  TwoSided.clip_window (window_strip ..) (measurable_lane R hg t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front
end
