module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Height.Table
import Mathlib.Tactic.Ring

/-! Moving a single shell index changes the precision affinely
on exactly the cells selected for that index. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Height

open MeasureTheory Filter StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Scaling.Equator.Window
open Letter.Window (Near)
open scoped ENNReal

open Mesh.Height.Minimum (cube mem_cube measurable_cube volume_cube)
open Block.Band (main mid unit start stop margin)
open Block (center width)
open Classical

variable {I : Type} [Fintype I]
    {n L : ℕ} {c v : Site} {C : Near × I → Finset Site} {tag : Near × I → Bool}
    {m δ : ℝ}

omit [Fintype I] in
theorem amount_eq_of_miss {i : Near × I} {k : Fin n}
    (hk : ¬hit n c L v C tag i k) (u : Fin n → ℝ) (t : ℝ) :
    amount c L v C tag i (Function.update u k t) = amount c L v C tag i u := by
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases he : l = k
  · subst l
    rw [ite_eq_right hk,ite_eq_right hk]
  rw [Function.update_of_ne he]

theorem Test.affine (h : Test n c L v C tag) {b : Bool} {x : Site}
    (hx : x ∈ targets C tag b) (m δ : ℝ) (a : Near × I → ℝ)
    (u : Fin n → ℝ) (k : Fin n) (t : ℝ) :
    (family c L v C tag m δ a b (Function.update u k t)).weight x =
      (family c L v C tag m δ a b u).weight x + (t - u k) * speed c L v C tag m δ x k := by
  obtain ⟨i,_,hi⟩ := mem_targets.mp hx
  rw [family,family,h.weight hi,h.weight hi,h.speed_eq hi]
  split
  · rename_i hk
    rw [h.amount_eq hk,h.amount_eq hk,Function.update_self]
    ring
  · rename_i hk
    rw [amount_eq_of_miss hk,mul_zero,add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Height
end
