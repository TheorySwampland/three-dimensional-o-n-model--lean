module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Half
import Mathlib.Tactic.Linarith

/-! Two complementary choices of the polar side give a
purely polar and a purely ordinary profile upon taking the union
and the intersection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Real Set Metric Biarc
open Terminal (sign)
open Latitude (widths)
open Bow.Fan (Chart across)

variable {θ d u β w l b : ℝ} {g : Chart} {X Y : ℝ → Set ℂ}
    {p : ℝ → ℂ} {side : Bool}

theorem opposite (a : ℝ) (s : Bool) : sign (!s) a = -sign s a := by
  cases s <;> simp [Terminal.sign]

theorem Pin.outer_four (h : Pin θ d u β w l g X Y p b) (he : OnRay true p b)
    (hx : Switch true side θ d b l p X) (hy : Switch true (!side) θ d b l p Y) :
    Four θ w l g X Y p := by
  refine ⟨h.tangent he first hx,h.tangent he second hy,h.one inside ?_,h.round he outside ?_⟩
  · intro r hr x ha
    obtain ⟨hl,hu⟩ := hx r hr x ha
    obtain ⟨hl',hu'⟩ := hy r hr x ha
    rw [opposite,neg_nonneg] at hl'
    rw [opposite,neg_nonpos] at hu'
    have hi := outer_bigger (h.panel.scene.view hr) b
    rw [mem_inter_iff]
    rcases le_total 0 (sign side (across x b)) with hh|hh
    · rw [hl hh,hu' hh]
      exact ⟨And.right,fun ht => ⟨hi ht,ht⟩⟩
    rw [hu hh,hl' hh]
    exact ⟨And.left,fun ht => ⟨ht,hi ht⟩⟩
  intro r hr x ha
  obtain ⟨hl,hu⟩ := hx r hr x ha
  obtain ⟨hl',hu'⟩ := hy r hr x ha
  rw [opposite,neg_nonneg] at hl'
  rw [opposite,neg_nonpos] at hu'
  have hi := outer_bigger (h.panel.scene.view hr) b
  rw [mem_union]
  rcases le_total 0 (sign side (across x b)) with hh|hh
  · rw [hl hh,hu' hh]
    exact ⟨fun ht => ht.elim id (fun hk => hi hk),Or.inl⟩
  rw [hu hh,hl' hh]
  exact ⟨fun ht => ht.elim (fun hk => hi hk) id,Or.inr⟩

theorem Pin.inner_four (h : Pin θ d u β w l g X Y p b) (he : OnRay false p b)
    (hx : Switch false side θ d b l p X) (hy : Switch false (!side) θ d b l p Y) :
    Four θ w l g X Y p := by
  refine ⟨h.tangent he first hx,h.tangent he second hy,h.round he inside ?_,h.one outside ?_⟩
  · intro r hr x ha
    obtain ⟨hl,hu⟩ := hx r hr x ha
    obtain ⟨hl',hu'⟩ := hy r hr x ha
    rw [opposite,neg_nonneg] at hl'
    rw [opposite,neg_nonpos] at hu'
    have hi := inner_smaller (h.panel.scene.view hr) b
    rw [mem_inter_iff]
    rcases le_total 0 (sign side (across x b)) with hh|hh
    · rw [hl hh,hu' hh]
      exact ⟨And.left,fun ht => ⟨ht,hi ht⟩⟩
    rw [hu hh,hl' hh]
    exact ⟨And.right,fun ht => ⟨hi ht,ht⟩⟩
  intro r hr x ha
  obtain ⟨hl,hu⟩ := hx r hr x ha
  obtain ⟨hl',hu'⟩ := hy r hr x ha
  rw [opposite,neg_nonneg] at hl'
  rw [opposite,neg_nonpos] at hu'
  have hi := inner_smaller (h.panel.scene.view hr) b
  rw [mem_union]
  rcases le_total 0 (sign side (across x b)) with hh|hh
  · rw [hl hh,hu' hh]
    exact ⟨fun ht => ht.elim (fun hk => hi hk) id,Or.inr⟩
  rw [hu hh,hl' hh]
  exact ⟨fun ht => ht.elim id (fun hk => hi hk),Or.inl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
