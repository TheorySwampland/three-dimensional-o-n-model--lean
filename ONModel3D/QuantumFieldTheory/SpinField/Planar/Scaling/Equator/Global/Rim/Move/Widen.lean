module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Move.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Move.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Band.Slope.Definition
import Mathlib.Tactic.Linarith

/-! The new side includes the line through the old corner. These two isometries
carry the extended tray onto the exact union with that side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move

open MeasureTheory Set Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump
open Arm.Slot (charge charge_eq)

open scoped ComplexConjugate

variable {S : Finset Sweep.Site → ℝ} {r d w q t H u : ℝ}

def rightAt (u t : ℝ) (z : ℂ) : ℂ := ⟨u-z.re,z.im+t*u⟩

theorem reverse_pull (ht : TranslationInvariant S) (hf : Inner.FlipInvariant S)
    (u t : ℝ) : Pull S (rightAt u t) := by
  refine pull_mirror ht hf ⟨⟨u,t*u⟩,-1,fun z => ?_⟩
  apply Complex.ext <;> simp [rightAt] <;> ring

theorem right_move (a b t H : ℝ) :
    rightAt b t ⁻¹' tray a b t H = wall (a+b) (-t) (H+t*b) := by
  ext z
  simp only [rightAt,tray,wall,mem_preimage,mem_ofPred_eq]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨by linarith only [h₂],by linarith only [h₁],by linarith only [h₃],
      by linarith only [h₄]⟩
  rintro ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨by linarith only [h₂],by linarith only [h₁],by linarith only [h₃],
    by linarith only [h₄]⟩

theorem join_wall (r d t H W : ℝ) (hw : 0 < W) (hu : 0 < 4*r - (1-d)*r) :
    tray (4*r-(1-d)*r) W t H = wall W t H ∪ extra r d t H := by
  ext z
  simp only [tray,wall,extra,mem_union,mem_ofPred_eq]
  grind

theorem left_added (p : Scale r d w q t H) :
    leftAt ((1-d)*r) t ⁻¹' tray (4*r) ((1-d)*r) t H =
      wall (2*((1-d)*r)) t (H-t*((1-d)*r)) ∪ extra r d t (H-t*((1-d)*r)) := by
  rw [← join_wall _ _ _ _ _ (by linarith only [p.radius,p.half_span.1])
    (by linarith only [p.radius,p.half_span.2])]
  ext z
  simp only [leftAt,tray,mem_preimage,mem_ofPred_eq]
  exact and_congr (by constructor <;> intro h <;> linarith only [h])
    (and_congr (by constructor <;> intro h <;> linarith only [h])
      (and_congr (by constructor <;> intro h <;> linarith only [h])
        (by constructor <;> intro h <;> linarith only [h])))

theorem right_added (p : Scale r d w q t H) :
    rightAt ((1-d)*r) t ⁻¹' tray (4*r) (4*r) t H =
      wall (4*r+(1-d)*r) (-t) (H+t*((1-d)*r)) ∪ extra r d (-t) (H+t*((1-d)*r)) := by
  rw [← join_wall _ _ _ _ _ (by linarith only [p.radius,p.half_span.1])
    (by linarith only [p.radius,p.half_span.2])]
  ext z
  simp only [rightAt,tray,mem_preimage,mem_ofPred_eq]
  rw [and_left_comm]
  exact and_congr (by constructor <;> intro h <;> linarith only [h])
    (and_congr (by constructor <;> intro h <;> linarith only [h])
      (and_congr (by constructor <;> intro h <;> linarith only [h])
        (by constructor <;> intro h <;> linarith only [h])))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move
end
