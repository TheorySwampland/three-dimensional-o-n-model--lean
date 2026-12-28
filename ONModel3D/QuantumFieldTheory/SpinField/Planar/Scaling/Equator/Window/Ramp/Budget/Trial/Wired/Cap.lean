module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Far
import Mathlib.Tactic.Linarith

/-! A remote contracted face and the local pin set are both
outside the small arm test. On the other side, the row against the
remote face is controlled at the large radius. -/

@[expose] public section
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


def Cap (H : ℝ) (N : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ x : ↥(box N), ∀ B : Finset ↥(box N),
    (∀ i ∈ B, (r:ℝ) ≤ 4*‖i.val-x.val‖) →
      fixed (freeGraph betaChi_pos.le (box N)) x B ≤ H * level betaChi r

theorem cap (ht : Current.BoundedTwist) : ∃ H : ℝ, 1 ≤ H ∧ ∀ N, Cap H N := by
  obtain ⟨H,hH,h⟩ := remote_of_boundedTwist ht
  exact ⟨H,hH,fun N r hr => h betaChi ⟨betaChi_pos,le_rfl⟩ r hr N⟩

namespace Far
variable (h : Far s d A c)
include h

theorem distant (x : ↥(box N)) (hx : x.val ∈ box (3*s)) (i : ↥(box N)) (hi : i ∈ A) :
    (d:ℝ) ≤ 4*‖i.val-x.val‖ := by
  have hu := mem_box_norm.mp hx
  push_cast at hu
  have hv : 40*(s:ℝ) ≤ d := by exact_mod_cast h.large
  linarith only [h.away i hi,hu,hv,norm_le_norm_sub_add i.val x.val,Nat.cast_nonneg (α := ℝ) s]

theorem arm (hc : Cap H N) : Arm G₁ (position c) S betaChi H s := by
  intro y hy hy'
  cases y with
  | none =>
    change ‖c‖ ≤ 3*s at hy'
    linarith only [h.separated,hy',Nat.cast_nonneg (α := ℝ) s]
  | some x =>
    change 5*(s:ℝ) ≤ 4*‖x.val‖ at hy
    change ‖x.val‖ ≤ 3*s at hy'
    have hx : x.val ∈ box (3*s) := by rw [mem_box_norm]; push_cast; exact hy'
    have hh := fixed_merged G A (Weak.left s N) x
    rw [h.plain hx] at hh
    refine hh.trans (hc s h.positive x _ ?_)
    intro i hi
    rcases mem_union.mp hi with hu|hu
    · have hm := norm_le_norm_sub_add x.val i.val
      rw [norm_sub_rev] at hm
      linarith only [hy,hm,mem_box_norm.mp (mem_left.mp hu)]
    exact (Nat.cast_le.mpr (show s ≤ d by have := h.large; omega)).trans (h.distant x hx i hu)

theorem term (hc : Cap H N) (x : Site) (hx : x ∈ box (3*s)) :
    response G₁ 1 none (sample N x) ≤ H * level betaChi d := by
  let y := place N 0 x
  have he : y.val = x := by
    unfold y
    rw [place_eq (fun _ hu =>
      Cut.box_subset (show 3*s ≤ N by have := h.room; omega) (by rwa [zero_add])) _ hx,zero_add]
  have hy : y.val ∈ box (3*s) := he.symm ▸ hx
  rw [sample,Function.comp_apply,response_comm,← h.plain hy,response_eq_fixed]
  exact hc d (by have := h.large; have := h.positive; omega) y A (h.distant y hy)

end Far
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired
