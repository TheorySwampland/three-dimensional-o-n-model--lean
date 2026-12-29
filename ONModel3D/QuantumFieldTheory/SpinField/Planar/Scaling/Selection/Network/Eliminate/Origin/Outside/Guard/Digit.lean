module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Digit

/-! The angular digits and their relative entropy on an arbitrary lattice window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard

open MeasureTheory InformationTheory Filter StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (digit measurable_digit)
open Equator.Plane.Bridge (code_embedding)
open Equator.Prior.Square (shannon finite_relative site)
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)

def bits (k : ℕ) (A : Finset Site) : Finset (Site × ℕ) := A ×ˢ Finset.range k

theorem mem_bits {k : ℕ} {A : Finset Site} {i : Site × ℕ} :
    i ∈ bits k A ↔ i.1 ∈ A ∧ i.2 < k := by
  rw [bits, Finset.mem_product, Finset.mem_range]

theorem bits_union (k : ℕ) (A B : Finset Site) : bits k (A ∪ B) = bits k A ∪ bits k B :=
  Finset.union_product

def word (σ : SpinConfiguration 2) (i : Site × ℕ) : Bool := digit i.2 (σ i.1)

theorem measurable_word : Measurable word :=
  Measurable.of_eval fun i => (measurable_digit i.2).comp (measurable_pi_apply i.1)

def encoded (ν : ProbabilityMeasure (SpinConfiguration 2)) : ProbabilityMeasure ((Site × ℕ) → Bool) :=
  ν.map word

def table (A : Finset Site) (k : ℕ) (η : QFTModel.ONModel3D.Pattern 2 A) : UniqueCFT.Entropy.Pattern (bits k A) :=
  fun i => digit i.val.2 (η ⟨i.val.1,(mem_bits.mp i.property).1⟩)

theorem measurable_table (A : Finset Site) (k : ℕ) : Measurable (table A k) :=
  Measurable.of_eval fun i => (measurable_digit i.val.2).comp (measurable_pi_apply _)

theorem table_mono (A : Finset Site) :
    Monotone fun k => MeasurableSpace.comap (table A k) inferInstance := by
  intro k j h
  let keep (w : UniqueCFT.Entropy.Pattern (bits j A)) : UniqueCFT.Entropy.Pattern (bits k A) := fun i =>
    w ⟨i.val,mem_bits.mpr ⟨(mem_bits.mp i.property).1,(mem_bits.mp i.property).2.trans_le h⟩⟩
  have hk : Measurable keep := Measurable.of_eval fun _ => measurable_pi_apply _
  change MeasurableSpace.comap (keep ∘ table A j) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hk.comap_le

theorem table_full (A : Finset Site) :
    (inferInstance : MeasurableSpace (QFTModel.ONModel3D.Pattern 2 A)) ≤
      ⨆ k, MeasurableSpace.comap (table A k) inferInstance := by
  refine iSup_le fun i => ?_
  rw [← code_embedding.comap_eq, MeasurableSpace.comap_comp]
  change MeasurableSpace.comap _ (⨆ j : ℕ, MeasurableSpace.comap (fun b : ℕ → Bool => b j) _) ≤ _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun j => ?_
  rw [MeasurableSpace.comap_comp]
  have hi : (i.val,j) ∈ bits (j+1) A := mem_bits.mpr ⟨i.property,j.lt_succ_self⟩
  refine le_trans ?_ (le_iSup (fun k => MeasurableSpace.comap (table A k) inferInstance) (j+1))
  change MeasurableSpace.comap ((fun w : UniqueCFT.Entropy.Pattern (bits (j+1) A) => w ⟨(i.val,j),hi⟩) ∘ table A (j+1)) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le

private def slot {A : Finset Site} {k : ℕ} (p : UniqueCFT.Entropy.Pattern (bits k A)) (x : ↥A) : Set (Spin 2) :=
  {y | ∀ i : ↥(bits k A), i.val.1 = x.val → digit i.val.2 y = p i}

private theorem slot_read (A : Finset Site) (k : ℕ) (σ : SpinConfiguration 2) (x : ↥A) :
    slot (readPattern (bits k A) (word σ)) x = {y | ∀ j < k, digit j y = digit j (σ x.val)} := by
  ext y
  refine ⟨fun h j hj => ?_, fun h i hi => ?_⟩
  · exact h ⟨(x.val,j),mem_bits.mpr ⟨x.property,hj⟩⟩ rfl
  · change digit i.val.2 y = digit i.val.2 (σ i.val.1)
    rw [hi]
    exact h i.val.2 (mem_bits.mp i.property).2

private theorem reference_cell (A : Finset Site) (k : ℕ) (p : UniqueCFT.Entropy.Pattern (bits k A)) :
    ((reference 2 A).map (table A k)).real {p} = ∏ x : ↥A, (sphereLaw 2).real (slot p x) := by
  have hs : table A k ⁻¹' {p} = Set.univ.pi (slot p) := by
    ext η
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi]
    refine ⟨fun h x i hi => ?_, fun h => funext fun i => ?_⟩
    · rw [← h]
      exact congrArg (digit i.val.2) (congrArg η (Subtype.ext hi.symm))
    · exact h _ i rfl
  rw [measureReal_def, Measure.map_apply (measurable_table A k) (measurableSet_singleton p), hs,
    reference, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A : Finset Site}

theorem weight_eq (A : Finset Site) (k : ℕ) (p : UniqueCFT.Entropy.Pattern (bits k A)) :
    ((ν.toMeasure.map (read A)).map (table A k)).real {p} = UniqueCFT.Entropy.weight (encoded ν) p := by
  rw [Measure.map_map (measurable_table A k) (continuous_read _).measurable, UniqueCFT.Entropy.weight, encoded,
    ProbabilityMeasure.toMeasure_map, measureReal_def, measureReal_def,
    Measure.map_apply ((measurable_table A k).comp (continuous_read _).measurable)
      (measurableSet_singleton p), Measure.map_apply measurable_word (measurableSet_cylinder p)]
  rfl

private theorem sum_weight_eq (A : Finset Site) (k : ℕ) (F : UniqueCFT.Entropy.Pattern (bits k A) → ℝ) :
    ∑ p, UniqueCFT.Entropy.weight (encoded ν) p * F p = ∫ σ, F (readPattern (bits k A) (word σ)) ∂ν.toMeasure := by
  have hm : Measurable (table A k ∘ read (N := 2) A) :=
    (measurable_table A k).comp (continuous_read _).measurable
  have : IsProbabilityMeasure (ν.toMeasure.map (table A k ∘ read A)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have h := integral_map (μ := ν.toMeasure) hm.aemeasurable (f := F)
    (measurable_of_countable F).aestronglyMeasurable
  rw [integral_fintype .of_finite] at h
  refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) h
  rw [smul_eq_mul, ← weight_eq, Measure.map_map (measurable_table A k) (continuous_read _).measurable]

theorem shannon_eq (h : ν.toMeasure.map (read A) ≪ reference 2 A) (k : ℕ) :
    shannon (encoded ν) (bits k A) + ∑ x ∈ A, site ν k x =
      -(klDiv ((ν.toMeasure.map (read A)).map (table A k))
        ((reference 2 A).map (table A k))).toReal := by
  have ha := h.map (measurable_table A k)
  have : IsProbabilityMeasure (ν.toMeasure.map (read (N := 2) A)) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_read _).measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((ν.toMeasure.map (read A)).map (table A k)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_table A k).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((reference 2 A).map (table A k)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_table A k).aemeasurable).mpr inferInstance
  have hs (p : UniqueCFT.Entropy.Pattern (bits k A)) : UniqueCFT.Entropy.weight (encoded ν) p *
      Real.log (((reference 2 A).map (table A k)).real {p}) =
      ∑ x : ↥A, UniqueCFT.Entropy.weight (encoded ν) p * Real.log ((sphereLaw 2).real (slot p x)) := by
    rcases eq_or_ne (UniqueCFT.Entropy.weight (encoded ν) p) 0 with h0 | h0
    · simp [h0]
    have hr : ((reference 2 A).map (table A k)).real {p} ≠ 0 := by
      intro h'
      rw [measureReal_eq_zero_iff] at h'
      exact h0 (by rw [← weight_eq, measureReal_eq_zero_iff]; exact ha h')
    rw [reference_cell] at hr ⊢
    rw [Real.log_prod fun x hx => Finset.prod_ne_zero_iff.mp hr x hx, Finset.mul_sum]
  have ht : ∑ p : UniqueCFT.Entropy.Pattern (bits k A), UniqueCFT.Entropy.weight (encoded ν) p *
      Real.log (((reference 2 A).map (table A k)).real {p}) = ∑ x ∈ A, site ν k x := by
    simp only [hs]
    refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun x _ => ?_)).trans (Finset.sum_coe_sort A (site ν k))
    rw [sum_weight_eq A k fun p => Real.log ((sphereLaw 2).real (slot p x))]
    simp only [slot_read]
    rfl
  rw [finite_relative ha]
  simp only [weight_eq, mul_sub, Finset.sum_sub_distrib, ht, shannon]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard
end
