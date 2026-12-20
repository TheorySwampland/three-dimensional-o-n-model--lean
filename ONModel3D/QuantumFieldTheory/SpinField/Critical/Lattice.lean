module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Centering

/-! Sampling at a positive mesh with a prescribed unit. The single strong-dual
sum is independent of the test and has no exceptional spin configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open Filter MeasureTheory
open scoped InnerProductSpace Topology

variable {N : ℕ+} {z : Spacing → Spacing} {F : Spacing → SpinConfiguration N → Field N}

/-- Physical lattice spacing `a` corresponds to a box of linear size `1/a`. -/
def inverseMesh (a : Spacing) : OrderedPhase.Scale :=
  ⟨a.val⁻¹, inv_pos.mpr a.property⟩

theorem samplePoint_inverseMesh (a : Spacing) (x : Site) :
    OrderedPhase.samplePoint (inverseMesh a) x = fun i => a.val * (x i : ℝ) := by
  funext i
  simp [OrderedPhase.samplePoint, inverseMesh, mul_comm]

/-- Change the overall scalar of the uncentered field, leaving the physical
sampling locations and the common spin configuration fixed. -/
def latticeField (z : Spacing → Spacing) (a : Spacing) (σ : SpinConfiguration N) : Field N :=
  ((a.val ^ 3 * (z a).val) / (inverseMesh a).val ^ (-(5 : ℝ) / 2)) •
    OrderedPhase.fluctuation 0 (inverseMesh a) σ

theorem continuous_latticeField (z : Spacing → Spacing) (a : Spacing) :
    Continuous (latticeField (N := N) z a) := by
  unfold latticeField
  exact (continuous_const_smul
    ((a.val ^ 3 * (z a).val) / (inverseMesh a).val ^ (-(5 : ℝ) / 2))).comp
      (OrderedPhase.continuous_fluctuation (0 : SpinSpace N) (inverseMesh a))

theorem isLatticeField (z : Spacing → Spacing) : IsLatticeField (N := N) z (latticeField z) := by
  refine fun a => ⟨(continuous_latticeField z a).measurable, fun σ f => ?_⟩
  have h := (OrderedPhase.isFluctuation 0 (inverseMesh a)).2 σ f
  have hp := (Real.rpow_pos_of_pos (inverseMesh a).property (-(5 : ℝ) / 2)).ne'
  apply (h.mul_left ((a.val ^ 3 * (z a).val) / (inverseMesh a).val ^ (-(5 : ℝ) / 2))).congr_fun
  intro x
  rw [sub_zero, ← mul_assoc, div_mul_cancel₀ _ hp, ← samplePoint_inverseMesh]
  rfl

theorem IsLatticeField.eq_latticeField (h : IsLatticeField z F) : F = latticeField z := by
  funext a σ
  ext f
  exact ((h a).2 σ f).unique (((isLatticeField z) a).2 σ f)

theorem exists_unique_latticeField (N : ℕ+) (z : Spacing → Spacing) :
    ∃! F : Spacing → SpinConfiguration N → Field N, IsLatticeField z F :=
  ⟨latticeField z, isLatticeField z, fun _ h => h.eq_latticeField⟩

theorem IsLatticeField.continuous (h : IsLatticeField z F) (a : Spacing) : Continuous (F a) :=
  h.eq_latticeField.symm ▸ continuous_latticeField z a

/-- At a fixed mesh the whole image of the spin space is compact. Thus every
continuous scalar observable is integrable, even for non-Gibbs input laws. -/
theorem IsLatticeField.integrable (h : IsLatticeField z F)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Spacing)
    {g : Field N → ℝ} (hg : Continuous g) :
    Integrable g (ν.map (F a)).toMeasure := by
  rw [ProbabilityMeasure.toMeasure_map, integrable_map_measure hg.aestronglyMeasurable
    (h a).1.aemeasurable]
  exact (hg.comp (h.continuous a)).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem IsLatticeField.integrable_product (h : IsLatticeField z F)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Spacing) {n : ℕ} (f : Fin n → SpinTest N) :
    Integrable (fun ω : Field N => ∏ i, ω (f i)) (ν.map (F a)).toMeasure :=
  h.integrable ν a (OrderedPhase.continuous_product f)

theorem IsLatticeField.mixedMoment_map (h : IsLatticeField z F)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Spacing) {n : ℕ} (f : Fin n → SpinTest N) :
    mixedMoment (ν.map (F a)) f = ∫ σ, ∏ i, F a σ (f i) ∂ν.toMeasure :=
  integral_map (h a).1.aemeasurable (OrderedPhase.continuous_product f).aestronglyMeasurable

theorem IsLatticeField.integral_zero (h : IsLatticeField z F)
    {ν : ProbabilityMeasure (SpinConfiguration N)} (hν : IsTranslationInvariant ν)
    (hm : magnetization ν = 0) (a : Spacing) (f : SpinTest N) :
    (∫ ω, ω f ∂(ν.map (F a)).toMeasure) = 0 := by
  have hc : Continuous fun ω : Field N => ω f := continuous_eval_const f
  rw [h.eq_latticeField, ProbabilityMeasure.toMeasure_map, integral_map
    (continuous_latticeField z a).measurable.aemeasurable hc.aestronglyMeasurable]
  simp only [latticeField, smul_apply, smul_eq_mul, integral_const_mul,
    OrderedPhase.integral_fluctuation_zero hν hm, mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
