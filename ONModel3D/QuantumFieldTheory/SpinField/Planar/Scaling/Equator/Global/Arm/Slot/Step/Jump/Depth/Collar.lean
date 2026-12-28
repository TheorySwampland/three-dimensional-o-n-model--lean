module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Depth.Buffer
import Mathlib.Tactic.Linarith

/-! # The two rectangular margins around the actual step

A uniform height bound on the graph gives the two full
rectangles used to discard the finite vertical cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Depth

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R t u q L : ℝ} {F : Frame}

theorem graph_bound (h : Test F) (x : ℝ) : |F.graph x| ≤ 4*F.e := by
  obtain ⟨s,hs,hg⟩ := h.graph
  rw [hg]
  split
  · rw [abs_zero]; exact (abs_nonneg s).trans hs
  exact hs

theorem low_core (h : Test F) : core F ⊆ F.lower := by
  rintro z ⟨hx,hy,hz⟩
  have hh := (abs_le.mp (graph_bound h (F.x z))).1
  have h₁ : F.y z < F.graph (F.x z) - F.e := by linarith only [hz,hh,h.positive]
  refine ⟨⟨⟨hx,abs_lt.mpr ⟨hy,?_⟩⟩,?_⟩,?_⟩
  · linarith only [hy,hz,h.positive]
  · change F.y z < F.graph (F.x z); linarith only [h₁,h.positive]
  intro ht
  linarith only [h₁,(abs_lt.mp ht.2.2).1]

theorem high_core (h : Test F) : core (reverse F) ⊆ F.upper := by
  intro z hz
  rw [core,reverse_span] at hz
  change z ∈ span F (- -(6*F.e)) (- -(8*F.R)) at hz
  rw [neg_neg,neg_neg] at hz
  obtain ⟨hx,hy,hz⟩ := hz
  have hh := (abs_le.mp (graph_bound h (F.x z))).2
  have h₁ : F.graph (F.x z) + F.e < F.y z := by linarith only [hy,hh,h.positive]
  refine ⟨⟨⟨hx,abs_lt.mpr ⟨?_,hz⟩⟩,?_⟩,?_⟩
  · linarith only [hy,hz,h.positive]
  · change F.graph (F.x z) ≤ F.y z; linarith only [h₁,h.positive]
  intro ht
  linarith only [h₁,(abs_lt.mp ht.2.2).2]

theorem low_range (h : Test F) : F.band ∪ F.lower ⊆ range F := by
  rintro z (hz|hz)
  · exact ⟨hz.1.1,(abs_lt.mp hz.1.2).1,
      by linarith only [(abs_lt.mp hz.2.2).2,(abs_le.mp (graph_bound h (F.x z))).2,h.positive]⟩
  exact ⟨hz.1.1.1,(abs_lt.mp hz.1.1.2).1,by
    have ht : F.y z < F.graph (F.x z) := hz.1.2
    linarith only [ht,(abs_le.mp (graph_bound h (F.x z))).2,h.positive]⟩

theorem high_range (h : Test F) : F.band ∪ F.upper ⊆ range (reverse F) := by
  rw [range,reverse_span]
  change _ ⊆ span F (-(6*F.e)) (- -(8*F.R))
  rw [neg_neg]
  rintro z (hz|hz)
  · exact ⟨hz.1.1,by
      linarith only [(abs_lt.mp hz.2.2).1,(abs_le.mp (graph_bound h (F.x z))).1,h.positive],
      (abs_lt.mp hz.1.2).2⟩
  exact ⟨hz.1.1.1,by
    have ht : F.graph (F.x z) ≤ F.y z := hz.1.2
    linarith only [ht,(abs_le.mp (graph_bound h (F.x z))).1,h.positive],
    (abs_lt.mp hz.1.1.2).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Depth
end
