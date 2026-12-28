module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Strip.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Origin
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Strip

/-! Charge every translated observation outside the guard to one
distant record. The remaining common record inside the guard grows
by one translated layer block at a time. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Strip.Face

open StatisticalMechanics MeasureTheory NonGaussian Finset
open Stress.Fixed.Construction.Displacement
open Report.Layer (cmi)

variable (d : Face) {U B : Finset Site} {n a k : ℕ} {out : Bool}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

def remote (n : ℕ) (U B : Finset Site) :=
  ((range (n+1)).biUnion fun a => move (d.offset a) U ∪ move (d.offset a) B) \
    d.guard (3*n)

theorem remote_disjoint (n : ℕ) (U B : Finset Site) :
    Disjoint (d.remote n U B) (d.guard (3*n)) := sdiff_disjoint

theorem remote_right (U : Finset Site) (ha : a ≤ n) (hb : Disjoint B (d.guard (4*n))) :
    move (d.offset a) B ⊆ d.remote n U B := by
  intro x hx
  refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨a,mem_range.mpr (by omega),mem_union_right _ hx⟩,?_⟩
  obtain ⟨y,rfl⟩ := (Equiv.addLeft (d.offset a)).surjective x
  exact fun hh => disjoint_left.mp hb ((mem_move _ _).mp hx) (d.padding ha hh)

theorem remote_left (B : Finset Site) (ha : a ≤ n) (h : d.Local n out U) :
    move (d.offset a) U ⊆ (d.core n out ∪ d.slab a) ∪ d.remote n U B := by
  rw [← d.translated h ha]
  intro x hx
  by_cases hh : x ∈ d.guard (3*n)
  · exact mem_union_left _ (mem_inter.mpr ⟨hx,hh⟩)
  exact mem_union_right _ (mem_sdiff.mpr
    ⟨mem_biUnion.mpr ⟨a,mem_range.mpr (by omega),mem_union_left _ hx⟩,hh⟩)

theorem transfer (hν : IsFreeBoundaryState betaChi ν)
    (h : d.Local n out U) (hb : Disjoint B (d.guard (4*n))) (ha : a+k ≤ n) :
    cmi ν U (d.slab k) B ≤
      cmi ν (d.core n out ∪ d.slab a) (d.slab (a+k) \ d.slab a) (d.remote n U B) := by
  have hp : a ≤ n := by omega
  rw [← Centered.translated_cmi hν (d.offset a),d.translate,
    Recovery.Layer.cmi_eq,Recovery.Layer.cmi_eq]
  refine Recovery.Layer.transfer (Recovery.Layer.submodular hν) ?_ (d.remote_left B hp h)
    (d.remote_right U hp hb) ?_
  · rw [← d.translated h hp]
    exact inter_subset_left
  · exact (d.remote_disjoint _ _ _).symm.mono_left
      (sdiff_subset.trans (d.slab_subset (by omega)))

theorem add_prefix (ν : ProbabilityMeasure (SpinConfiguration 2)) (W F : Finset Site)
    (a k : ℕ) :
    cmi ν (W ∪ d.slab a) (d.slab (a+k) \ d.slab a) F + cmi ν W (d.slab a) F =
      cmi ν W (d.slab (a+k)) F := by
  have hh : (W ∪ d.slab a) ∪ (d.slab (a+k) \ d.slab a) = W ∪ d.slab (a+k) := by
    rw [union_assoc,union_sdiff_of_subset (d.slab_mono (Nat.le_add_right a k))]
  rw [cmi,cmi,cmi,hh]
  ring

theorem telescope (hν : IsFreeBoundaryState betaChi ν)
    (h : d.Local n out U) (hb : Disjoint B (d.guard (4*n))) {m : ℕ} (hm : m*k ≤ n) :
    (m:ℝ) * cmi ν U (d.slab k) B ≤ cmi ν (d.core n out) (d.slab (m*k)) (d.remote n U B) := by
  induction m with
  | zero => simp [d.slab_zero,cmi]
  | succ m ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul,add_comm]
    rw [Nat.succ_mul] at hm
    exact (add_le_add (d.transfer hν h hb hm) (ih (by omega))).trans_eq (d.add_prefix ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Strip.Face
