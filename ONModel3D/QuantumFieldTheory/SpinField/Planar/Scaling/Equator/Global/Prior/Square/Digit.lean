module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Read.Code
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Register
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Refine
import Mathlib.Tactic.Linarith

/-! # Digits of the angles on a finite planar set

The first k digits of finitely many angles generate the full record as
k grows. Their Shannon entropy differs from the relative entropy of
the digits by a sum of single-site terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Square

open MeasureTheory InformationTheory Filter StatisticalMechanics UniqueCFT.Entropy
open scoped ENNReal Topology
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Plane (Bit place data block word digit mem_block measurable_word measurable_digit)
open Plane.Bridge (Row code_embedding)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A : Finset Sweep.Site}

/-- The first k digits of the spins on a planar set. -/
def table (A : Finset Sweep.Site) (k : ℕ) (η : QFTModel.ONModel3D.Pattern 2 (flat A)) :
    Row (block k A) :=
  fun i => digit i.val.2 (η ⟨place i.val.1, Finset.mem_image_of_mem _ (mem_block.mp i.property).1⟩)

theorem table_read (A : Finset Sweep.Site) (k : ℕ) (σ : SpinConfiguration 2) :
    table A k (read (flat A) σ) = readPattern (block k A) (word σ) := rfl

theorem measurable_table (A : Finset Sweep.Site) (k : ℕ) : Measurable (table A k) :=
  Measurable.of_eval fun i => (measurable_digit i.val.2).comp (measurable_pi_apply _)

theorem table_mono (A : Finset Sweep.Site) :
    Monotone fun k => MeasurableSpace.comap (table A k) inferInstance := by
  intro k j h
  let f (w : Row (block j A)) : Row (block k A) := fun i =>
    w ⟨i.val, mem_block.mpr ⟨(mem_block.mp i.property).1, (mem_block.mp i.property).2.trans_le h⟩⟩
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  change MeasurableSpace.comap (f ∘ table A j) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hf.comap_le

theorem table_full (A : Finset Sweep.Site) :
    (inferInstance : MeasurableSpace (QFTModel.ONModel3D.Pattern 2 (flat A))) ≤
      ⨆ k, MeasurableSpace.comap (table A k) inferInstance := by
  refine iSup_le fun i => ?_
  obtain ⟨a, ha, he⟩ := Finset.mem_image.mp i.property
  rw [← code_embedding.comap_eq, MeasurableSpace.comap_comp]
  change MeasurableSpace.comap _ (⨆ j : ℕ, MeasurableSpace.comap (fun b : ℕ → Bool => b j) _) ≤ _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun j => ?_
  rw [MeasurableSpace.comap_comp]
  have hm : (a, j) ∈ block (j + 1) A := mem_block.mpr ⟨ha, j.lt_succ_self⟩
  have hi : i = ⟨place a, Finset.mem_image_of_mem _ ha⟩ := Subtype.ext he.symm
  rw [hi]
  refine le_trans ?_ (le_iSup (fun k => MeasurableSpace.comap (table A k) inferInstance) (j + 1))
  change MeasurableSpace.comap ((fun w : Row (block (j + 1) A) => w ⟨(a, j), hm⟩) ∘ table A (j + 1)) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le

/-- Reference probability of the first k digits of one angle. -/
def mass (k : ℕ) (z : Spin 2) : ℝ :=
  (sphereLaw 2).real {y | ∀ j < k, digit j y = digit j z}

/-- The single-site part of the Shannon entropy. -/
def site (ν : ProbabilityMeasure (SpinConfiguration 2)) (k : ℕ) (x : Site) : ℝ :=
  ∫ σ, Real.log (mass k (σ x)) ∂ν.toMeasure

private def slot (A : Finset Sweep.Site) (k : ℕ) (p : Row (block k A)) (x : ↥(flat A)) :
    Set (Spin 2) := {y | ∀ i : ↥(block k A), place i.val.1 = x.val → digit i.val.2 y = p i}

private theorem slot_read (A : Finset Sweep.Site) (k : ℕ) (σ : SpinConfiguration 2) (x : ↥(flat A)) :
    slot A k (readPattern (block k A) (word σ)) x = {y | ∀ j < k, digit j y = digit j (σ x.val)} := by
  obtain ⟨a, ha, he⟩ := Finset.mem_image.mp x.property
  ext y
  refine ⟨fun h j hj => ?_, fun h i hi => ?_⟩
  · have := h ⟨(a, j), mem_block.mpr ⟨ha, hj⟩⟩ he
    rw [← he]
    exact this
  · rw [h i.val.2 (mem_block.mp i.property).2, ← hi]
    rfl

private theorem reference_cell (A : Finset Sweep.Site) (k : ℕ) (p : Row (block k A)) :
    ((reference 2 (flat A)).map (table A k)).real {p} = ∏ x : ↥(flat A), (sphereLaw 2).real (slot A k p x) := by
  have hs : table A k ⁻¹' {p} = Set.univ.pi (slot A k p) := by
    ext η
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi]
    refine ⟨fun h x i hi => ?_, fun h => funext fun i => ?_⟩
    · rw [← h]
      exact congrArg (digit i.val.2) (congrArg η (Subtype.ext hi.symm))
    · exact h _ i rfl
  rw [measureReal_def, Measure.map_apply (measurable_table A k) (measurableSet_singleton p), hs,
    reference, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

theorem weight_eq (A : Finset Sweep.Site) (k : ℕ) (p : Row (block k A)) :
    ((ν.toMeasure.map (read (flat A))).map (table A k)).real {p} = UniqueCFT.Entropy.weight (data ν) p := by
  rw [Measure.map_map (measurable_table A k) (continuous_read _).measurable, UniqueCFT.Entropy.weight, data,
    ProbabilityMeasure.toMeasure_map, measureReal_def, measureReal_def,
    Measure.map_apply ((measurable_table A k).comp (continuous_read _).measurable)
      (measurableSet_singleton p), Measure.map_apply measurable_word (measurableSet_cylinder p)]
  rfl

private theorem sum_weight_eq (A : Finset Sweep.Site) (k : ℕ) (F : Row (block k A) → ℝ) :
    ∑ p, UniqueCFT.Entropy.weight (data ν) p * F p = ∫ σ, F (readPattern (block k A) (word σ)) ∂ν.toMeasure := by
  have hm : Measurable (table A k ∘ read (N := 2) (flat A)) :=
    (measurable_table A k).comp (continuous_read _).measurable
  have : IsProbabilityMeasure (ν.toMeasure.map (table A k ∘ read (flat A))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have h := integral_map (μ := ν.toMeasure) hm.aemeasurable (f := F)
    (measurable_of_countable F).aestronglyMeasurable
  rw [integral_fintype .of_finite] at h
  refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) h
  rw [smul_eq_mul, ← weight_eq, Measure.map_map (measurable_table A k) (continuous_read _).measurable]

theorem shannon_eq (h : ν.toMeasure.map (read (flat A)) ≪ reference 2 (flat A)) (k : ℕ) :
    shannon (data ν) (block k A) + ∑ x ∈ flat A, site ν k x =
      -(klDiv ((ν.toMeasure.map (read (flat A))).map (table A k))
        ((reference 2 (flat A)).map (table A k))).toReal := by
  have ha := h.map (measurable_table A k)
  have : IsProbabilityMeasure (ν.toMeasure.map (read (N := 2) (flat A))) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_read _).measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((ν.toMeasure.map (read (flat A))).map (table A k)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_table A k).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((reference 2 (flat A)).map (table A k)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_table A k).aemeasurable).mpr inferInstance
  have hs (p : Row (block k A)) : UniqueCFT.Entropy.weight (data ν) p *
      Real.log (((reference 2 (flat A)).map (table A k)).real {p}) =
      ∑ x : ↥(flat A), UniqueCFT.Entropy.weight (data ν) p * Real.log ((sphereLaw 2).real (slot A k p x)) := by
    rcases eq_or_ne (UniqueCFT.Entropy.weight (data ν) p) 0 with h0 | h0
    · simp [h0]
    have hr : ((reference 2 (flat A)).map (table A k)).real {p} ≠ 0 := by
      intro h'
      rw [measureReal_eq_zero_iff] at h'
      exact h0 (by rw [← weight_eq, measureReal_eq_zero_iff]; exact ha h')
    rw [reference_cell] at hr ⊢
    rw [Real.log_prod fun x hx => Finset.prod_ne_zero_iff.mp hr x hx, Finset.mul_sum]
  have ht : ∑ p : Row (block k A), UniqueCFT.Entropy.weight (data ν) p *
      Real.log (((reference 2 (flat A)).map (table A k)).real {p}) = ∑ x ∈ flat A, site ν k x := by
    simp only [hs]
    refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun x _ => ?_)).trans
      (Finset.sum_coe_sort (flat A) (site ν k))
    rw [sum_weight_eq A k fun p => Real.log ((sphereLaw 2).real (slot A k p x))]
    simp only [slot_read]
    rfl
  rw [finite_relative ha]
  simp only [weight_eq, mul_sub, Finset.sum_sub_distrib, ht, shannon]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Square
end
