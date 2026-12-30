module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Strip.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Strip.Cost
import Mathlib.Tactic.Ring

/-! Translate the newly read face of a rectangle. Release the record
outside its guard, then telescope against a common distant record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Strip

open StatisticalMechanics Finset
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Recovery.Block.Strip (Face)
open Guard (information)

variable (d : Face) {U B : Finset Site} {n a k : ℕ} {out : Bool} {β : Length.Band}

theorem transfer
    (h : d.Local n out U) (hb : Disjoint B (d.guard (4*n))) (ha : a+k ≤ n) :
    information β U (d.slab k) B ≤
      information β (d.core n out ∪ d.slab a) (d.slab (a+k) \ d.slab a) (d.remote n U B) := by
  have hp : a ≤ n := by omega
  rw [← Sheet.Rect.translated_cmi β (d.offset a), d.translate, ← d.translated h hp]
  refine Guard.release β (d.remote_right U hp hb) ?_
    ((d.remote_disjoint _ _ _).symm.mono_left
      (sdiff_subset.trans (d.slab_subset (by omega))))
  intro x hx
  exact mem_sdiff.mpr
    ⟨mem_biUnion.mpr ⟨a,mem_range.mpr (by omega),mem_union_left _ (mem_sdiff.mp hx).1⟩,
      (mem_sdiff.mp hx).2⟩

theorem add_prefix (W F : Finset Site)
    (a k : ℕ) :
    information β (W ∪ d.slab a) (d.slab (a+k) \ d.slab a) F + information β W (d.slab a) F =
      information β W (d.slab (a+k)) F := by
  have hh : (W ∪ d.slab a) ∪ (d.slab (a+k) \ d.slab a) = W ∪ d.slab (a+k) := by
    rw [union_assoc,union_sdiff_of_subset (d.slab_mono (Nat.le_add_right a k))]
  simp only [information,Detect.Displacement.Report.Layer.cmi,hh]
  ring

theorem telescope
    (h : d.Local n out U) (hb : Disjoint B (d.guard (4*n))) {m : ℕ} (hm : m*k ≤ n) :
    (m:ℝ) * information β U (d.slab k) B ≤ information β (d.core n out) (d.slab (m*k)) (d.remote n U B) := by
  induction m with
  | zero => simp [d.slab_zero,information,Detect.Displacement.Report.Layer.cmi]
  | succ m ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul,add_comm]
    rw [Nat.succ_mul] at hm
    exact (add_le_add (transfer d h hb hm) (ih (by omega))).trans_eq (add_prefix d ..)

theorem increment {M m : ℕ} {A : ℝ}
    (hA : 0 < A) (hc : Sheet.Rect.Bound β n 9 A)
    (hw : d.Fits n M) (hm : 1 ≤ m) (hp : m*k ≤ n)
    (h : d.Local n out U) (hb : Disjoint B (d.guard (4*n))) :
    information β U (d.slab k) B ≤ ((M:ℝ)+2)^3 * A / m := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hm),mul_comm]
  refine (telescope d h hb hp).trans ?_
  obtain ⟨K,hK,he⟩ := d.core_shape n out
  have hh := d.remote_disjoint n U B
  have hI : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
  have ht := cost hc hA (d.remote n U B) Finset.univ K (by omega)
    (d.limits 1 (m*k) 0) (d.width hw hp)
    (hh.mono_right (d.slab_subset (by omega))) (by rw [he]; exact hh.mono_right (d.core_subset ..))
    (fun _ hx => hh.mono_right (d.shelter hp hx))
  rw [he,hI,Nat.cast_add,Nat.cast_ofNat] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Strip
