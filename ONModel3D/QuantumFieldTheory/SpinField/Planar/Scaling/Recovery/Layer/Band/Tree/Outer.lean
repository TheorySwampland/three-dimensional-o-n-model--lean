module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Forward

/-! Extend the reported word to a larger terminal box using only
the private draws in the extra layers. A specified larger word either
fixes the report or is incompatible with it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree

open MeasureTheory ProbabilityTheory
open Letter (Sensor Word)
open Critical
local notation "Ω" => SpinConfiguration 2

variable {A H U : Type} {n N m : ℕ}

def outer (n N : ℕ) := box N \ box n

def glue (n N : ℕ) (y : Word A n) (w : ↥(outer n N) → A) : Word A N :=
  fun i => if hi : i.val ∈ box n then y ⟨i.val,hi⟩
    else w ⟨i.val,Finset.mem_sdiff.mpr ⟨i.property,hi⟩⟩

def extra (n : ℕ) (v : Word A N) : ↥(outer n N) → A :=
  fun i => v ⟨i.val,(Finset.mem_sdiff.mp i.property).1⟩

theorem extract_glue (hn : n ≤ N) (y : Word A n) (w : ↥(outer n N) → A) :
    extract hn (glue n N y w) = y := by
  funext i
  simp only [extract,glue,dite_eq_left i.property]

theorem extra_glue (y : Word A n) (w : ↥(outer n N) → A) :
    extra n (glue n N y w) = w := by
  funext i
  simp only [extra,glue,dite_eq_right (Finset.mem_sdiff.mp i.property).2]

theorem glue_extract (hn : n ≤ N) (v : Word A N) :
    glue n N (extract hn v) (extra n v) = v := by
  funext i
  by_cases hi : i.val ∈ box n <;> simp only [glue,hi,extract,extra,↓reduceDIte]

variable [Fintype A] {c : Site} {L : ℕ}

theorem split_weight (Q : Sensor A c L) (hn : n ≤ N) (v : Word A N) (σ : Ω) :
    (panel Q (outer n N) σ).mass (extra n v) * Q.weight (extract hn v) σ =
      Q.weight v σ := by
  let f (i : Site) := if hi : i ∈ box N then (Q.read σ i).mass (v ⟨i,hi⟩) else 1
  have h := Finset.prod_sdiff (f := f) (Cut.box_subset hn)
  rw [← Finset.prod_coe_sort (box N \ box n) f,← Finset.prod_coe_sort (box n) f,
    ← Finset.prod_coe_sort (box N) f] at h
  have h₁ (i : ↥(outer n N)) :
      f i = (Q.read σ i).mass (extra n v i) := by
    simp only [f,extra,dite_eq_left (Finset.mem_sdiff.mp i.property).1]
  have h₂ (i : ↥(box n)) : f i = (Q.read σ i).mass (extract hn v i) := by
    simp only [f,extract,dite_eq_left (Cut.box_subset hn i.property)]
  have h₃ (i : ↥(box N)) : f i = (Q.read σ i).mass (v i) := by
    simp only [f,dite_eq_left i.property]
  change (∏ i : ↥(outer n N), f i) * (∏ i : ↥(box n), f i) =
    ∏ i : ↥(box N), f i at h
  simp_rw [h₁,h₂,h₃] at h
  exact h

variable [Fintype H] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace H] [MeasurableSingletonClass H] [MeasurableSpace U]
    (P : Tree A H c L) (x : Word H m → U)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem left_extract (hm : m ≤ n) (hn : n ≤ N) (v : Word A N) (σ : Ω) :
    P.left x (extract hn v) σ = P.left x v σ := by
  have he (i : ↥(box m)) :
      (P.reverse (extract hn v)).read σ i = (P.reverse v).read σ i := by
    simp only [reverse,dite_eq_left (Cut.box_subset hm i.property),
      dite_eq_left (Cut.box_subset (hm.trans hn) i.property),extract]
  have hh : panel (P.reverse (extract hn v)) (box m) σ =
      panel (P.reverse v) (box m) σ := congrArg UniqueCFT.Report.Law.array (funext he)
  rw [left,left,readout,readout,Kernel.map_apply _ (measurable_of_finite _),
    Kernel.map_apply _ (measurable_of_finite _)]
  exact congrArg (fun p : UniqueCFT.Report.Law (Word H m) =>
    (UniqueCFT.Observation.finiteLaw p.mass).map x) hh

omit [MeasurableSpace H] [MeasurableSingletonClass H] in
theorem right_glue (hn : n ≤ N) (σ : Ω) (y : Word A n) (v : Word A N) :
    (P.right (outer n N) (glue n N) y σ).real {v} =
      ({y} : Set (Word A n)).indicator 1 (extract hn v) *
      (panel P.output (outer n N) σ).mass (extra n v) := by
  rw [right,readout,Kernel.map_apply _ (measurable_of_finite _),
    map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton _)]
  by_cases hy : extract hn v = y
  · subst y
    have he : glue n N (extract hn v) ⁻¹' ({v} : Set (Word A N)) = {extra n v} := by
      ext w
      exact ⟨fun h => (extra_glue _ w).symm.trans (congrArg (extra n) h),
        fun h => (congrArg (glue n N (extract hn v)) h).trans (glue_extract hn v)⟩
    rw [he,coins_mass]
    simp
  · have he : glue n N y ⁻¹' ({v} : Set (Word A N)) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun w h => hy ?_
      exact (congrArg (extract hn) h).symm.trans (extract_glue hn y w)
    rw [he]
    simp [hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree
end
