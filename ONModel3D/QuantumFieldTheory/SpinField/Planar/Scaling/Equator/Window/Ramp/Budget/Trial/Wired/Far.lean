module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Point
import Mathlib.Tactic.Linarith

/-! A single distant patch contracted to one vertex. The physical
coordinates near the inner endpoint and the ordinary lattice step
rule are unchanged by this contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph response response_comm)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot fixed)
open Thermal.Length Thermal.Length.Weak
open Thermal.Length.Arrival (place place_eq)
open Critical

variable {s d N r t l : ℕ} {c z : Site} {A : Finset ↥(box N)} {K H M : ℝ}
local notation "G" => freeGraph betaChi_pos.le (box N)
local notation "G₁" => identify G (oneRoot A)
local notation "S" => Finset.image some (Weak.left s N)


def position (c : Site) (x : Option ↥(box N)) : Site := x.elim c Subtype.val

structure Far (s d : ℕ) (A : Finset ↥(box N)) (c : Site) : Prop where
  positive : 1 ≤ s
  large : 40*s ≤ d
  room : 4*s ≤ N
  many : A.Nontrivial
  remote : (d:ℝ) ≤ 2*‖c‖
  away : ∀ x ∈ A, (d:ℝ) ≤ 2*‖x.val‖
  located : ∀ z ∈ box (3*s), ∀ u : ℕ, u ≤ 3*s →
    ∃ r : ℕ, 1 ≤ r ∧ (∀ x ∈ A, x.val-c ∈ box r) ∧
      ∃ j : Fin 3, (30:ℤ)*r+u ≤ |c j-z j|

namespace Far
variable (h : Far s d A c)
include h

theorem separated : 10 * (s:ℝ) < ‖c‖ := by
  have h₀ : 40 * (s:ℝ) ≤ d := by exact_mod_cast h.large
  linarith only [h₀,h.remote,show 0 < (s:ℝ) from Nat.cast_pos.mpr h.positive]

theorem plain {x : ↥(box N)} (hx : x.val ∈ box (3*s)) : oneRoot A x = some x := by
  refine ite_eq_right fun hm => ?_
  have he := mem_box_norm.mp hx
  push_cast at he
  linarith only [he,h.away x hm,show 40 * (s:ℝ) ≤ d by exact_mod_cast h.large,
    show 0 < (s:ℝ) from Nat.cast_pos.mpr h.positive]

theorem avoids (hz : z ∈ box (3*s)) (hr : r ≤ 3*s) : c-z ∉ box r := by
  intro hx
  have hu := (mem_box_norm.mp hx).trans (Nat.cast_le.mpr hr)
  have hv := mem_box_norm.mp hz
  push_cast at hu hv
  linarith only [hu,hv,norm_le_norm_sub_add c z,h.separated,Nat.cast_nonneg (α := ℝ) s]

theorem frame : Remote.Frame G₁ (oneRoot A) ∅ (position c) 0 (3*s) := by
  have hz : (0 : Site) ∈ box (3*s) := mem_box_norm.mpr (by simp)
  have hv : c ∉ box (3*s) := by simpa only [sub_zero] using h.avoids hz le_rfl
  rw [show position (N := N) c = Remote.optionPos c 0 (N := N) by
    funext i; cases i <;> simp [position,Remote.optionPos]]
  exact Remote.identified_in_box betaChi_pos.le hv (by simp) ⟨c,h.located 0 hz _ le_rfl⟩

theorem reach : Local G₁ (position c) none S s := by
  refine ⟨?_,?_,fun i j hij hj => h.frame.jump i j hij
    (Cut.box_subset (by omega : 2*s ≤ 3*s) hj)⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_left.mp hx
  intro hx
  have hi : ‖c‖ ≤ ((3*s:ℕ):ℝ) := mem_box_norm.mp hx
  push_cast at hi
  linarith only [h.separated,hi,Nat.cast_nonneg (α := ℝ) s]

theorem recover (y : Option ↥(box N)) (hy : position c y ∈ box (3*s)) :
    sample N (position c y) = y := by
  have hp : (place N 0 (position c y)).val ∈ box (3*s) := by
    rw [place_eq (fun _ ht => Cut.box_subset (show 3*s ≤ N by have := h.room; omega) (by rwa [zero_add])) _ hy,
      zero_add]
    exact hy
  rw [sample,Function.comp_apply,← h.plain hp]
  exact h.frame.recover y hy

end Far

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired
end
