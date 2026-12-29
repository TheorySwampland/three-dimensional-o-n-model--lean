module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Row.Current
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Sum the two-label estimate at three times the reference radius.
The charge and the magnetic readings use the same temperature. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired

open Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter
open Critical.Drop (axial)
open NonGaussian.Qualification (amplitude)
open Thermal.Length.Arrival (four average place place_eq)
open Thermal.Length (in_band)
open Equator.Window.Ramp.Budget.Trial.Wired.Pair (average_const)

variable {β : Length.Band} {α A C : ℝ} {s d N : ℕ}

private theorem three (h : Power.Row (XY.freeState β) α C (3*s)) (hA : 0 < A)
    (hs : 1 ≤ s) (d : ℕ) :
    A * axial (XY.freeState β) (3*s) *
      (amplitude (XY.freeState β) d / amplitude (XY.freeState β) (3*s)) ≤
    9*A*C * axial (XY.freeState β) s *
      (amplitude (XY.freeState β) d / amplitude (XY.freeState β) s) := by
  have h₁ := h.free.amplitude_pos s
  have h₂ := h.free.amplitude_pos (3*s)
  have h₃ := h.free.amplitude_pos d
  have h₄ : s ≤ 3*s := by omega
  have ha := h.free.axial_pos s
  have hh := mul_le_mul (h.free.regular.axial_antitone h₄) (dilation h hs h₄ le_rfl) h₁.le ha.le
  field_simp
  push_cast at hh
  linarith only [hh]

theorem average_of_pair (h : Power.Row (XY.freeState β) α C (3*s)) (hA : 0 < A)
    (hs : 1 ≤ s) (hN : 3*s ≤ N)
    (hp : ∀ x y : ↥(box N), x.val ∈ box (3*s) → y.val ∈ box (3*s) →
      four (graph β d N) none none (some x) (some y) 1 ≤
        A * axial (XY.freeState β) (3*s) *
          (amplitude (XY.freeState β) d / amplitude (XY.freeState β) (3*s))) :
    average (graph β d N) (box (3*s)) (Length.Weak.sample N) none none 1 ≤
      9*A*C * axial (XY.freeState β) s *
        (amplitude (XY.freeState β) d / amplitude (XY.freeState β) s) := by
  have hm (x : Site) (hx : x ∈ box (3*s)) : (place N 0 x).val ∈ box (3*s) := by
    rw [place_eq (fun _ hu => Critical.Cut.box_subset hN
      (by rwa [zero_add])) _ hx,zero_add]
    exact hx
  have hb : 0 < (box (3*s)).card := card_pos.mpr ⟨0,by simp [Critical.mem_box_norm]⟩
  refine le_trans (average_const _ _ _ _ hb ?_) (three h hA hs d)
  intro x hx y hy
  exact hp _ _ (hm x hx) (hm y hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired
end
