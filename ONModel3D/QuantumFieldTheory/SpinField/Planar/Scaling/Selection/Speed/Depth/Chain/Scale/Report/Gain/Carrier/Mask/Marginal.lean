module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Mask.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Link

/-! The three marginals of the masked experiment recover letters on
their actual spatial regions, with the same private center factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory Reference Meet.Reading
open Recovery.Layer.Band.Tree
open Recovery.Letter (Sensor Word)
open UniqueCFT.Report (Law)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {c : Site} {L m n N : ℕ}

private theorem sum_glue_exterior (p : Letters A) (h : m ≤ n) (x : Word A m) :
    (∑ z : ↥(outer m n) → A, entries p (box n) (glue m n x z)) = entries p (box m) x := by
  have hs := fiber p.toMeasure (Critical.Cut.box_subset h) x
  change (∑ v : Word A n with extract h v = x, entries p (box n) v) =
    entries p (box m) x at hs
  rw [← hs]
  refine Finset.sum_bij' (fun z _ => glue m n x z) (fun v _ => extra m v) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro z _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, extract_glue h]
  · intro v _
    exact Finset.mem_univ _
  · intro z _
    exact extra_glue _ _
  · intro v hv
    rw [← (Finset.mem_filter.mp hv).2, glue_extract h]

private theorem sum_glue_interior (p : Letters A) (h : m ≤ n) (z : ↥(outer m n) → A) :
    (∑ x : Word A m, entries p (box n) (glue m n x z)) = entries p (outer m n) z := by
  have hs := fiber p.toMeasure (Finset.sdiff_subset : outer m n ⊆ box n) z
  change (∑ v : Word A n with extra m v = z, entries p (box n) v) =
    entries p (outer m n) z at hs
  rw [← hs]
  refine Finset.sum_bij' (fun x _ => glue m n x z) (fun v _ => extract h v) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro x _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, extra_glue]
  · intro v _
    exact Finset.mem_univ _
  · intro x _
    exact extract_glue h _ _
  · intro v hv
    rw [← (Finset.mem_filter.mp hv).2, glue_extract h]

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem glue_nested (hm : m ≤ n) (y : Word A n) (x : Word A m)
    (z : ↥(outer n N) → A) :
    glue n N (glue m n x (extra m y)) z =
      glue m N x (extra m (glue n N y z)) := by
  funext i
  by_cases hi : i.val ∈ box m
  · simp only [glue, dite_eq_left hi, dite_eq_left (Critical.Cut.box_subset hm hi)]
  · by_cases hj : i.val ∈ box n <;> simp only [glue, extra, hi, hj, ↓reduceDIte]

variable (P : Sensor A c L) (b : Law A) (ν : ProbabilityMeasure Ω) {p : Letters A}

theorem mask_inner (ha : ∀ j (v : Word A j), P.mass ν v = entries p (box j) v)
    (hm : m ≤ n) (hn : n ≤ N) (y : Word A n) (x : Word A m) :
    ((sample P b m n N ν).map (fun w => (w.1, w.2.1))).real {(y, x)} =
      entries p (box n) (glue m n x (extra m y)) *
        ∏ i : ↥(box m), b.mass (extract hm y i) := by
  rw [map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton _),
    split_event (f := fun w => w.2.2) (measurable_of_finite _)]
  have he (z : ↥(outer n N) → A) :
      {w : Word A n × Word A m × (↥(outer n N) → A) |
        w.2.2 = z ∧ w ∈ (fun w => (w.1, w.2.1)) ⁻¹' {(y, x)}} = {(y, x, z)} := by
    ext w
    rcases w with ⟨w, u, v⟩
    simp [and_left_comm, and_assoc, and_comm]
  simp_rw [he, mask_atom P b ν hm hn, ha]
  rw [← Finset.sum_mul, sum_glue_exterior p hn]

theorem mask_outer (ha : ∀ j (v : Word A j), P.mass ν v = entries p (box j) v)
    (hm : m ≤ n) (hn : n ≤ N) (y : Word A n) (x : Word A m) (z : ↥(outer n N) → A) :
    ((sample P b m n N ν).map (fun w => (w.1, w.2.2))).real {(y, z)} =
      entries p (outer m N) (extra m (glue n N (glue m n x (extra m y)) z)) *
        ∏ i : ↥(box m), b.mass (extract hm y i) := by
  rw [map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton _),
    split_event (f := fun w => w.2.1) (measurable_of_finite _)]
  have he (u : Word A m) :
      {w : Word A n × Word A m × (↥(outer n N) → A) |
        w.2.1 = u ∧ w ∈ (fun w => (w.1, w.2.2)) ⁻¹' {(y, z)}} = {(y, u, z)} := by
    ext w
    rcases w with ⟨w, v, w'⟩
    simp [and_left_comm]
  simp_rw [he, mask_atom P b ν hm hn, ha, glue_nested hm y, extra_glue]
  rw [← Finset.sum_mul, sum_glue_interior p (hm.trans hn)]

theorem mask_ring (ha : ∀ j (v : Word A j), P.mass ν v = entries p (box j) v)
    (hm : m ≤ n) (hn : n ≤ N) (y : Word A n) :
    ((sample P b m n N ν).map Prod.fst).real {y} =
      entries p (outer m n) (extra m y) * ∏ i : ↥(box m), b.mass (extract hm y i) := by
  have hp : (sample P b m n N ν).map Prod.fst =
      ((sample P b m n N ν).map (fun w => (w.1, w.2.1))).map Prod.fst := by
    rw [Measure.map_map measurable_fst (measurable_of_finite _)]
    rfl
  have : IsProbabilityMeasure ((sample P b m n N ν).map (fun w => (w.1, w.2.1))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance
  rw [hp, map_measureReal_apply measurable_fst (measurableSet_singleton _),
    split_event (f := Prod.snd) measurable_snd]
  have he (x : Word A m) :
      {w : Word A n × Word A m | w.2 = x ∧ w ∈ Prod.fst ⁻¹' {y}} = {(y, x)} := by
    ext w
    rcases w with ⟨u, v⟩
    simp [and_comm]
  simp_rw [he, mask_inner P b ν ha hm hn]
  rw [← Finset.sum_mul, sum_glue_interior p hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
