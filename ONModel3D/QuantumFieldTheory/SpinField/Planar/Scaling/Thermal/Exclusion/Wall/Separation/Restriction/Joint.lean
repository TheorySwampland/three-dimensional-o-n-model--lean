module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Restriction.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Collar
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Joint compactness for the unnormalized two-source laws. The two
real colour marginals have a common upper bound, although the joint
law may become singular. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Restriction

open Critical MeasureTheory Filter Set Uniqueness
open NonGaussian (betaChi)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (TemperedField)
open scoped Topology ENNReal NNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} (h : Realizes ν S p u Q)
  {ι : Type*} {l : Filter ι} {j : ι → ℕ} {P : ι → Pair} {d A t : ℝ}

def joint (t : ℝ) (n : ℕ) (p : Pair) : FiniteMeasure (Field 2) :=
  ⟨(fieldMeasure p).toMeasure.map (vector h t n),inferInstance⟩

def Compared (t : ℝ) (n : ℕ) (p : Pair) (C : ℝ≥0) : Prop :=
  ∀ a : Fin (2 : ℕ+), (fieldMeasure p).toMeasure.map (column h t n a) ≤
    (C : ℝ≥0∞) • vacuum.map (column h t n a)

theorem compare (hj : Tendsto j l atTop) (hw : Current.BoundedTwist)
    (hb : SourceBounds l (u ∘ j) P d A) (ht : 0 < t) :
    ∃ C : ℝ≥0, ∀ᶠ i in l, Compared h t (j i) (P i) C := by
  have ha := hb.positive
  obtain ⟨C,_,hd⟩ := single_eventual TemperedField (N := u ∘ j) (P := P) (s := t) hw
    ⟨A^2 * (128 : ℝ)^d,by positivity,collar hb (h.strict.tendsto_atTop.comp hj) ht⟩
  refine ⟨C.toNNReal,?_⟩
  filter_upwards [hd] with i hi
  intro a
  exact hi (column_single h t (j i) a)

variable {h} {n : ℕ} {q : Pair} {C : ℝ≥0}

theorem Compared.mass (hc : Compared h t n q C) : (joint h t n q).mass ≤ C := by
  have hle := hc 0 Set.univ
  simp only [smul_apply,smul_eq_mul,Measure.map_apply (column_continuous h t n 0).measurable
    MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one] at hle
  apply ENNReal.coe_le_coe.mp
  change (( ((fieldMeasure q).toMeasure.map (vector h t n)) univ).toNNReal : ℝ≥0∞) ≤ _
  rw [ENNReal.coe_toNNReal (measure_ne_top _ _),
    Measure.map_apply (vector_continuous ..).measurable .univ,Set.preimage_univ]
  exact hle

theorem Compared.tail (hc : Compared h t n q C) {δ : ℝ≥0} {K : Fin (2 : ℕ+) → Set TemperedField}
    (hk : ∀ a, IsCompact (K a))
    (hd : ∀ a, (vacuum.map (column h t n a)) (K a)ᶜ ≤ δ) :
    (joint h t n q) (Critical.assemble (N := 2) '' {z | ∀ a, z a ∈ K a})ᶜ ≤
      C * δ + C * δ := by
  let E := fun a => column h t n a ⁻¹' (K a)ᶜ
  let U := Critical.assemble (N := 2) '' {z | ∀ a, z a ∈ K a}
  have hu : IsCompact U := (isCompact_pi_infinite hk).image (continuous_assemble 2)
  have hop (a) : (fieldMeasure q).toMeasure (E a) ≤ C * (δ : ℝ≥0∞) := by
    have hle := hc a (K a)ᶜ
    rw [smul_apply,smul_eq_mul,Measure.map_apply (column_continuous ..).measurable
      (hk a).measurableSet.compl] at hle
    exact hle.trans (mul_le_mul le_rfl (hd a) (by positivity) (by positivity))
  have he : vector h t n ⁻¹' Uᶜ ⊆ E 0 ∪ E 1 := by
    intro σ hσ
    by_contra hbad
    apply hσ
    refine ⟨fun a => column h t n a σ,?_,rfl⟩
    change ∀ a : Fin 2, column h t n a σ ∈ K a
    exact Fin.forall_fin_two.mpr ⟨Classical.byContradiction fun h₀ => hbad (Or.inl h₀),
      Classical.byContradiction fun h₁ => hbad (Or.inr h₁)⟩
  apply ENNReal.coe_le_coe.mp
  change (((fieldMeasure q).toMeasure.map (vector h t n) Uᶜ).toNNReal : ℝ≥0∞) ≤ _
  rw [ENNReal.coe_toNNReal (measure_ne_top _ _), ENNReal.coe_add, ENNReal.coe_mul,
    Measure.map_apply (vector_continuous ..).measurable hu.measurableSet.compl]
  exact (measure_mono he).trans ((measure_union_le _ _).trans (add_le_add (hop 0) (hop 1)))

theorem compact (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hj : Tendsto j l atTop) (hw : Current.BoundedTwist)
    (hb : SourceBounds l (u ∘ j) P d A) (ht : 0 < t) :
    ∃ K : Set (FiniteMeasure (Field 2)), IsCompact K ∧
      ∀ᶠ i in l, joint h t (j i) (P i) ∈ K := by
  obtain ⟨C,hC⟩ := compare h hj hw hb ht
  let δ := fun m : ℕ => (1 : ℝ≥0) / (m+1)
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu : Tendsto (fun m => C * δ m + C * δ m) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (hd.const_mul C).add (hd.const_mul C)
  have hk (m : ℕ) (a : Fin (2 : ℕ+)) := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (column_tight h hν hS hp t a) (δ m) (by
      exact ENNReal.coe_pos.mpr (show 0 < δ m by unfold δ; positivity))
  choose K hK htail using hk
  let U := fun m => Critical.assemble (N := 2) '' {z | ∀ a, z a ∈ K m a}
  have hc (m) : IsCompact (U m) :=
    (isCompact_pi_infinite (hK m)).image (continuous_assemble 2)
  have hc' (m) : IsCompact (partialSups U m) := by
    simpa [partialSups_eq_accumulate] using isCompact_accumulate hc m
  refine ⟨_,isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le C hu hc'
    (.inr (partialSups U).monotone),?_⟩
  filter_upwards [hC] with i hi
  refine ⟨hi.mass,fun m => ?_⟩
  have hle : U m ⊆ partialSups U m := le_partialSups U m
  exact ((joint h t (j i) (P i)).apply_mono (Set.compl_subset_compl.mpr hle)).trans
    (hi.tail (hK m) fun a => htail m a _ (mem_range_self (j i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Restriction
