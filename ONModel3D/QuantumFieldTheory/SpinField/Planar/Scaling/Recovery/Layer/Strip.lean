module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Origin
import Mathlib.Tactic.Linarith

/-!
# Reading a block of layers at the near end of a strip

Translate the block successively into the strip. Retain the common
far end of the strip as the end of the conditioning interval, and
charge all layers past this end to the distant record. The resulting
increments telescope to one conditional information with a single
rectangular conditioning set.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer

open Critical NonGaussian Scaling.Equator.Window MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction.Displacement UniqueCFT.Entropy Finset
open Report.Layer (Strip marginalEntropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r k m N : ℕ} {B F : Finset Site}

theorem submodular (hν : IsFreeBoundaryState betaChi ν) : Submodular (marginalEntropy ν) := by
  let T := Ramp.White.table hν 1
  intro U V
  have he : Ramp.truth (U ∩ V) = Ramp.truth U ∩ Ramp.truth V := by
    unfold Ramp.truth
    exact image_inter _ _ Sum.inl_injective
  rw [← T.marginal, ← T.marginal, ← T.marginal, ← T.marginal, he, Ramp.truth_union]
  exact T.ssa _ _

theorem cmi_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (J P Q : Finset Site) :
    Report.Layer.cmi ν J P Q = cmi (marginalEntropy ν) P J Q := by
  rw [Report.Layer.cmi, cmi, union_comm P J]
  ring

private theorem transfer {S : Finset Site → ℝ} (hs : Submodular S)
    {J P U : Finset Site} (hj : J ⊆ U) (hu : U ⊆ J ∪ F)
    (hb : B ⊆ F) (hd : Disjoint P F) :
    cmi S P U B ≤ cmi S P J F := by
  have he : U \ J ⊆ F := fun _ hx =>
    (mem_union.mp (hu (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2
  have h : P ∩ (U \ J) ⊆ J := fun _ hx =>
    (disjoint_left.mp hd (mem_inter.mp hx).1 (he (mem_inter.mp hx).2)).elim
  have hm := hs.cmi_le_chain (D := B) h
  rw [union_sdiff_of_subset hj] at hm
  exact hm.trans (hs.cmi_mono (Subset.refl _) (union_subset he hb) hd)

namespace Strip

variable (d : Strip r)

def offset (a : ℕ) : Site := Pi.single d.axis (if d.positive then -(a : ℤ) else a)

theorem offset_mem (a : ℕ) : offset d a ∈ box a := by
  rw [PhaseDiagram.Pressure.box_mem_iff]
  intro i
  by_cases hi : i = d.axis
  · cases h : d.positive <;> simp [offset, hi, h]
  · simp [offset, hi]

theorem translate (a n : ℕ) :
    move (offset d a) (d.D n) = d.D (a+n) \ d.D a := by
  ext x
  obtain ⟨y,rfl⟩ := (Equiv.addLeft (offset d a)).surjective x
  change offset d a + y ∈ _ ↔ offset d a + y ∈ _
  have he : d.height (offset d a+y) = d.height y - a := by
    cases h : d.positive <;> simp [Report.Layer.Strip.height, h, offset] <;> omega
  have ht (j : Fin 3) (hj : j ≠ d.axis) : (offset d a+y) j = y j := by
    simp [offset, hj]
  rw [mem_move, d.band, d.mem, he]
  refine and_congr (by omega) (and_congr (by omega) ?_)
  exact forall_congr' fun j => forall_congr' fun hj => by rw [ht j hj]

theorem translate_tail (a k n : ℕ) :
    move (offset d a) (d.D (k+n) \ d.D k) = d.D (a+k+n) \ d.D (a+k) := by
  rw [show move (offset d a) (d.D (k+n) \ d.D k) =
      move (offset d a) (d.D (k+n)) \ move (offset d a) (d.D k) from Finset.map_sdiff _ _,
    translate, translate, ← Nat.add_assoc]
  have ha := d.mono (Nat.le_add_right a k)
  ext x
  simp only [mem_sdiff]
  have : x ∈ d.D a → x ∈ d.D (a+k) := fun hx => ha hx
  tauto

private theorem charge (hν : IsFreeBoundaryState betaChi ν)
    (hd : Disjoint (d.D (m*k)) F)
    (ht : d.D (m*k+N) \ d.D N ⊆ F) (a : ℕ) (ha : a+k ≤ m*k)
    (hb : move (offset d a) B ⊆ F) :
    Report.Layer.cmi ν (d.D (k+N) \ d.D k) (d.D k) B ≤
      cmi (marginalEntropy ν) F (d.D N \ d.D (a+k)) (d.D (a+k) \ d.D a) := by
  rw [← Centered.translated_cmi hν (offset d a), translate_tail, translate, cmi_eq, cmi_symm _ F]
  apply transfer (submodular hν) _ _ hb (hd.mono_left (sdiff_subset.trans (d.mono ha)))
  · exact sdiff_subset_sdiff (d.mono (by omega)) (Subset.refl _)
  · intro x hx
    obtain ⟨hx, he⟩ := mem_sdiff.mp hx
    by_cases hy : x ∈ d.D N
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hy,he⟩)
    · exact mem_union_right _ (ht (mem_sdiff.mpr ⟨d.mono (by omega) hx,hy⟩))

theorem telescope (hν : IsFreeBoundaryState betaChi ν)
    (hm : m*k ≤ N) (hd : Disjoint (d.D (m*k)) F)
    (ht : d.D (m*k+N) \ d.D N ⊆ F)
    (hb : ∀ a : ℕ, a+k ≤ m*k → move (offset d a) B ⊆ F) :
    (m : ℝ) * Report.Layer.cmi ν (d.D (k+N) \ d.D k) (d.D k) B ≤
      Report.Layer.cmi ν (d.D N \ d.D (m*k)) (d.D (m*k)) F := by
  let t := Report.Layer.cmi ν (d.D (k+N) \ d.D k) (d.D k) B
  let cost := fun a => cmi (marginalEntropy ν) F (d.D N \ d.D a) (d.D a)
  have step (a : ℕ) (ha : a+k ≤ m*k) : t + cost a ≤ cost (a+k) := by
    have h := charge d hν hd ht a ha (hb a ha)
    have hi := d.mono (Nat.le_add_right a k)
    have hj := d.mono (ha.trans hm)
    have hu : (d.D N \ d.D (a+k)) ∪ (d.D (a+k) \ d.D a) = d.D N \ d.D a := by
      ext x
      have h₁ : x ∈ d.D a → x ∈ d.D (a+k) := fun hx => hi hx
      have h₂ : x ∈ d.D (a+k) → x ∈ d.D N := fun hx => hj hx
      simp only [mem_union,mem_sdiff]
      tauto
    have he := cmi_chain (marginalEntropy ν) F (d.D N \ d.D (a+k))
      (d.D (a+k) \ d.D a) (d.D a)
    rw [sdiff_union_of_subset hi, hu] at he
    exact (add_le_add_left h _).trans_eq he.symm
  have hs (i : ℕ) (hi : i ≤ m) : (i : ℝ) * t ≤ cost (i*k) := by
    induction i with
    | zero =>
      have he : d.D 0 = ∅ := by ext x; rw [d.mem]; simp; omega
      simp [cost, he, cmi]
    | succ i ih =>
      rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact (add_le_add le_rfl (ih (by omega))).trans
        (step _ (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hi))
  rw [cmi_eq ν _ _ F, cmi_symm]
  exact hs m le_rfl

end Strip

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer
end
