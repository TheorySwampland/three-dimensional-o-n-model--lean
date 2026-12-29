module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Marginal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Digit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Angle.Rotation

/-! Every finite angle pattern has positive mass in the finite samples,
so the conditional product law charges every pattern. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Intersection

open MeasureTheory Set StatisticalMechanics UniqueCFT.Entropy
open Critical (Spacing)
open Scaling.Equator.Plane (Bit data sample layer block digit place mem_block measurable_digit)
open Scaling.Equator.Plane.Angle (turn step raise lower preserved)
open Scaling.Equator.Prior (flat)
open Scaling.Equator.Prior.Square
open Scaling.Equator.Loop.Time.Light (Index Patch)
open Scaling.Equator.Loop.Time.Light.Wave (rest)
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ENNReal

private def cell (k : ℕ) (b : ℕ → Bool) : Set (Spin 2) := {y | ∀ j < k, digit j y = b j}

private theorem cell_measurable (k : ℕ) (b : ℕ → Bool) : MeasurableSet (cell k b) := by
  have h : cell k b = ⋂ j ∈ Finset.range k, digit j ⁻¹' {b j} := by
    ext y
    simp [cell]
  rw [h]
  exact Finset.measurableSet_biInter _ fun j _ => measurable_digit j (measurableSet_singleton _)

private theorem cell_congr {k : ℕ} {b c : ℕ → Bool} (h : ∀ j < k, b j = c j) : cell k b = cell k c := by
  ext y
  exact forall₂_congr fun j hj => by rw [h j hj]

private theorem cell_update {k : ℕ} {b : ℕ → Bool} (h : 0 < sphereLaw 2 (cell k b)) (i : ℕ) (v : Bool) :
    0 < sphereLaw 2 (cell k (Function.update b i v)) := by
  by_cases hv : v = b i
  · rwa [hv, Function.update_eq_self]
  by_cases hi : i < k
  · have move (t : ℝ) (ht : ∀ y ∈ cell k b, digit i (turn t y) = v ∧
        ∀ j ≠ i, digit j (turn t y) = digit j y) :
        0 < sphereLaw 2 (cell k (Function.update b i v)) := by
      rw [← (preserved t).measure_preimage (cell_measurable k _).nullMeasurableSet]
      refine h.trans_le (measure_mono fun y hy j hj => ?_)
      obtain ⟨h₁, h₂⟩ := ht y hy
      by_cases hji : j = i
      · subst j
        rw [h₁, Function.update_self]
      · rw [h₂ j hji, hy j hj, Function.update_of_ne hji]
    cases v with
    | true =>
      refine move (step i) fun y hy => raise ?_
      rw [hy i hi]
      simpa using Ne.symm hv
    | false =>
      refine move (-step i) fun y hy => lower ?_
      rw [hy i hi]
      simpa using Ne.symm hv
  · rwa [cell_congr (c := b) fun j hj => Function.update_of_ne (show j ≠ i by omega) _ _]

private theorem cell_pos (k : ℕ) (b : ℕ → Bool) : 0 < sphereLaw 2 (cell k b) := by
  let ext' (c : Fin k → Bool) (j : ℕ) : Bool := if h : j < k then c ⟨j, h⟩ else false
  have hex : ∃ c : ℕ → Bool, 0 < sphereLaw 2 (cell k c) := by
    by_contra! h
    have hz : sphereLaw 2 (⋃ c : Fin k → Bool, cell k (ext' c)) = 0 :=
      measure_iUnion_null fun c => le_antisymm (h _) bot_le
    have hu : (⋃ c : Fin k → Bool, cell k (ext' c)) = univ := by
      refine eq_univ_of_forall fun y => mem_iUnion.mpr ⟨fun j => digit j y, fun j hj => ?_⟩
      simp [ext', hj]
    rw [hu, measure_univ] at hz
    exact one_ne_zero hz
  obtain ⟨c, hc⟩ := hex
  have hstep (n : ℕ) : 0 < sphereLaw 2 (cell k fun j => if j < n then b j else c j) := by
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      have h := cell_update ih n (b n)
      convert h using 3
      funext j
      by_cases hj : j = n
      · subst j
        simp
      · rw [Function.update_of_ne hj]
        by_cases hjn : j < n
        · rw [ite_eq_left hjn, ite_eq_left (hjn.trans n.lt_succ_self)]
        · rw [ite_eq_right hjn, ite_eq_right (by omega)]
  have h := hstep k
  rwa [cell_congr (c := b) fun j hj => ite_eq_left hj] at h

private theorem slot_pos (A : Finset Sweep.Site) (k : ℕ) (p : UniqueCFT.Entropy.Pattern (block k A))
    (x : ↥(flat A)) : 0 < (sphereLaw 2).real (slot A k p x) := by
  obtain ⟨a, ha, he⟩ := Finset.mem_image.mp x.property
  let b (j : ℕ) : Bool := if h : (a,j) ∈ block k A then p ⟨(a,j), h⟩ else false
  have hsub : cell k b ⊆ slot A k p x := by
    intro y hy i hi
    have hai : i.val.1 = a := Scaling.Equator.Plane.Bridge.place_inj (hi.trans he.symm)
    have hi' : i.val = (a, i.val.2) := Prod.ext hai rfl
    have hm : (a, i.val.2) ∈ block k A := hi' ▸ i.property
    rw [hy i.val.2 (mem_block.mp i.property).2]
    change (if h : (a, i.val.2) ∈ block k A then p ⟨(a, i.val.2), h⟩ else false) = p i
    rw [dite_eq_left hm]
    exact congrArg p (Subtype.ext hi'.symm)
  exact ENNReal.toReal_pos ((cell_pos k b).trans_le (measure_mono hsub)).ne' (measure_ne_top _ _)

/-- Every digit pattern on the sampled layer has positive mass. -/
theorem mass_pos (p : Index) (w : Law.Words p) : 0 < Law.mass p w := by
  let A := layer p.2.1
  let k := p.2.2
  let ν := sample p.2.1
  have hm := measurable_table A k
  have hr := (continuous_read (N := 2) (flat A)).measurable
  have hfit := Scaling.Equator.Prior.Volume.cube_fits (flat_box (Finset.Subset.refl A))
  have hac : reference 2 (flat A) ≪ ν.toMeasure.map (read (flat A)) := by
    rw [hfit.marginal]
    refine withDensity_absolutelyContinuous'
      ((Scaling.Equator.Prior.Volume.cube p.2.1).continuous_table _).measurable.ennreal_ofReal.aemeasurable
      (.of_forall fun η => ?_)
    exact (ENNReal.ofReal_pos.mpr ((Scaling.Equator.Prior.Volume.cube p.2.1).table_pos _ η)).ne'
  have hcell : 0 < ((reference 2 (flat A)).map (table A k)).real {w} := by
    rw [reference_cell]
    exact Finset.prod_pos fun x _ => slot_pos A k w x
  change 0 < UniqueCFT.Entropy.weight (data ν) w
  rw [← weight_eq (ν := ν) A k w]
  have : IsProbabilityMeasure (ν.toMeasure.map (read (N := 2) (flat A))) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((ν.toMeasure.map (read (flat A))).map (table A k)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine ENNReal.toReal_pos (fun hz => ?_) (measure_ne_top _ _)
  have h := hac.map hm hz
  rw [measureReal_def, h, ENNReal.toReal_zero] at hcell
  exact lt_irrefl _ hcell

theorem weight_rest_pos (p : Index) (s : Finset Bit) (w : Law.Words p) :
    0 < UniqueCFT.Entropy.weight (data (sample p.2.1)) (rest s w) :=
  (mass_pos p w).trans_le (Hole.Entropy.weight_restrict_le _ _ w)

theorem reference_pos (a : ℕ → Spacing) (X Y : Set ℂ) (p : Index) (w : Law.Words p) :
    0 < Law.reference a X Y p w :=
  div_pos (mul_pos (weight_rest_pos p _ w) (weight_rest_pos p _ w)) (weight_rest_pos p _ w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Intersection
