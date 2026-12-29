module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Move.Bottom
import Mathlib.Tactic.Linarith

/-! The last motion in global coordinates. The common horizontal edge omitted
between the two open buffer pieces has zero cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move

open MeasureTheory Set Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump
open Arm.Slot (charge charge_eq)

variable {S : Finset Sweep.Site → ℝ} {r d w q t H : ℝ} {E : Set ℂ}

def leftAt (u t : ℝ) (z : ℂ) : ℂ := ⟨z.re-u,z.im-t*u⟩

theorem left_rigid (u t : ℝ) : Front.Rigid (leftAt u t) := by
  refine ⟨Complex.mk (-u) (-(t*u)),1,fun z => ?_⟩
  apply Complex.ext <;> simp [leftAt] <;> ring

theorem left_move (a b t H : ℝ) :
    leftAt a t ⁻¹' tray a b t H = wall (b+a) t (H-t*a) := by
  ext z
  simp only [leftAt,tray,wall,mem_preimage,mem_ofPred_eq]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂],by linarith only [h₃],
      by linarith only [h₄]⟩
  rintro ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨by linarith only [h₁],by linarith only [h₂],by linarith only [h₃],
    by linarith only [h₄]⟩

theorem window_tray (a b t H : ℝ) : Sweep.Window (tray a b t H) := by
  have h := preimage_window (left_rigid (-a) t) (window_wall (b+a) t (H-t*a))
  rw [← left_move,← preimage_comp,
    show leftAt a t ∘ leftAt (-a) t = id by
      ext z
      simp [leftAt]] at h
  exact h

theorem bed_eq (r t H : ℝ) :
    liftBy H ⁻¹' tray (4*r) (4*r) t H = bed r t H := by
  ext z
  simp only [liftBy,tray,bed,mem_preimage,mem_ofPred_eq,abs_lt]
  grind

theorem extended_eq (p : Scale r d w q t H) :
    ∀ᵐ z ∂(volume : Measure ℂ),
      z ∈ bed r t H ∪ deep r ↔ liftBy H z ∈ tray (4*r) (4*r) t (H+5*r) := by
  filter_upwards [Front.avoid_im 0] with z hz
  simp only [bed,deep,tray,liftBy,mem_union,mem_ofPred_eq,abs_lt]
  by_cases h : |z.re| < 4*r
  · have hh := p.extended h
    have hr := p.radius
    grind
  rw [abs_lt] at h
  grind

theorem lower (hs : Submodular S) (ht : TranslationInvariant S)
    (p : Scale r d w q t H) (he : Sweep.Window E) (h : Near r d q t E) :
    gain S E (tray (4*r) (4*r) t H) - gain S E (tray (4*r) (4*r) t (H+5*r)) ≤
      base S r t (H+16*q/d*((1-d)*r)) - base S r t (H-16*q/d*((1-d)*r)) := by
  have hw := preimage_window (lift_rigid H) he
  have hd : Disjoint (liftBy H ⁻¹' E) (deep r) := by
    refine disjoint_left.mpr fun z hz hu => ?_
    have hh := (p.central h hz).2.1
    change _ < z.im-H at hh
    linarith only [hh,hu.2.2,p.radius]
  have h₁ := gain_pull ht (lift_rigid H) he (window_tray (4*r) (4*r) t H)
  rw [bed_eq] at h₁
  have h₂ := gain_congr ht (lift_rigid H) hw ((window_bed ..).union (window_deep ..))
    he (window_tray ..) (.of_forall fun _ => Iff.rfl) (extended_eq p)
  rw [← h₁,← h₂,gain_sub S hw (window_bed ..) (window_deep ..) hd]
  exact bottom_le hs p he h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move
end
