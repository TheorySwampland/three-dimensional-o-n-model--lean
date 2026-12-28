module

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Bounded continuous complex cylinders are dense for the law of any
family of real readings. We use the orthogonality argument for local
Ising observables, on the product of observations so that reflected and
unreflected windows can live on different sides of a sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection

open MeasureTheory Set BoundedContinuousFunction
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

variable {I : Type*}

/-- The finite set of measurements is chosen before the bounded test. -/
def cylinders (μ : Measure (I → ℝ)) : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {v | ∃ (s : Finset I) (F : (↥s → ℝ) →ᵇ ℂ), v =ᵐ[μ] fun x => F (s.restrict x)}
  zero_mem' := ⟨∅, 0, Lp.coeFn_zero ℂ 2 μ⟩
  add_mem' := by
    rintro x y ⟨s, F, hx⟩ ⟨t, G, hy⟩
    let L : C(↥(s ∪ t) → ℝ, ↥s → ℝ) :=
      ⟨fun z i => z ⟨i, Finset.mem_union_left _ i.property⟩, continuous_pi fun _ => continuous_apply _⟩
    let R : C(↥(s ∪ t) → ℝ, ↥t → ℝ) :=
      ⟨fun z i => z ⟨i, Finset.mem_union_right _ i.property⟩, continuous_pi fun _ => continuous_apply _⟩
    exact ⟨s ∪ t, F.compContinuous L + G.compContinuous R,
      (Lp.coeFn_add x y).trans (hx.add hy)⟩
  smul_mem' := by
    rintro c x ⟨s, F, hx⟩
    refine ⟨s, c • F, ?_⟩
    filter_upwards [Lp.coeFn_smul c x, hx] with y hy h
    rw [hy, Pi.smul_apply, h]
    rfl

variable {μ : Measure (I → ℝ)} [IsFiniteMeasure μ]

private theorem finite_reading (s : Finset I)
    (h : MeasurePreserving s.restrict μ (μ.map s.restrict)) (F : Lp ℂ 2 (μ.map s.restrict)) :
    Lp.compMeasurePreservingₗᵢ ℂ s.restrict h F ∈ (cylinders μ).topologicalClosure := by
  let ν := μ.map s.restrict
  let L : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ s.restrict h
  have hd : DenseRange (BoundedContinuousFunction.toLp 2 ν ℂ :
      ((↥s → ℝ) →ᵇ ℂ) →L[ℂ] Lp ℂ 2 ν) :=
    BoundedContinuousFunction.toLp_denseRange ℂ ν ℂ (p := 2) (by norm_num)
  refine closure_minimal ?_ ((Submodule.isClosed_topologicalClosure (cylinders μ)).preimage
    L.continuous) (hd F)
  rintro _ ⟨G, rfl⟩
  exact (cylinders μ).le_topologicalClosure ⟨s, G, (Lp.coeFn_compMeasurePreserving _ h).trans
    (h.quasiMeasurePreserving.ae_eq_comp (BoundedContinuousFunction.coeFn_toLp 2 ν ℂ G))⟩

private theorem indicator {U : Set (I → ℝ)}
    (hu : U ∈ measurableCylinders (fun _ : I => ℝ)) (hm : MeasurableSet U) :
    indicatorConstLp 2 hm (measure_ne_top μ U) (1 : ℂ) ∈ (cylinders μ).topologicalClosure := by
  obtain ⟨s, B, hb, rfl⟩ := (mem_measurableCylinders U).mp hu
  let ν := μ.map s.restrict
  have h : MeasurePreserving s.restrict μ ν := ⟨Finset.measurable_restrict _, rfl⟩
  let F := indicatorConstLp 2 hb (measure_ne_top ν B) (1 : ℂ)
  suffices indicatorConstLp 2 hm (measure_ne_top μ _) (1 : ℂ) =
      Lp.compMeasurePreservingₗᵢ ℂ s.restrict h F by
    rw [this]
    exact finite_reading s h F
  apply Lp.ext
  refine indicatorConstLp_coeFn.trans ((Lp.coeFn_compMeasurePreserving F h).trans
    ((h.quasiMeasurePreserving.ae_eq_comp (show F =ᵐ[ν] B.indicator (fun _ => (1:ℂ)) from
      indicatorConstLp_coeFn)).trans ?_)).symm
  exact .of_forall fun x => by simp [cylinder, Set.indicator]

private theorem annihilator {v : Lp ℂ 2 μ} (hv : v ∈ (cylinders μ)ᗮ)
    (U : Set (I → ℝ)) (hu : MeasurableSet U) : ∫ x in U, v x ∂μ = 0 := by
  have he (D : Set (I → ℝ)) (hD : D ∈ measurableCylinders (fun _ : I => ℝ)) :
      ∫ x in D, v x ∂μ = 0 := by
    have hd := MeasurableSet.of_mem_measurableCylinders hD
    rw [← L2.inner_indicatorConstLp_one hd (measure_ne_top μ D)]
    have hv' : v ∈ (cylinders μ).topologicalClosureᗮ := by
      rwa [Submodule.orthogonal_closure]
    exact (Submodule.mem_orthogonal _ _).mp hv' _ (indicator hD hd)
  have hzero : ∫ x, v x ∂μ = 0 := by
    have h := he _ (cylinder_mem_measurableCylinders (α := fun _ : I => ℝ)
      ∅ Set.univ MeasurableSet.univ)
    simpa using h
  have hi := (Lp.memLp v).integrable (by norm_num)
  induction U, hu using MeasurableSpace.induction_on_inter
      (generateFrom_measurableCylinders (α := fun _ : I => ℝ)).symm isPiSystem_measurableCylinders with
  | empty => simp
  | basic D hD => exact he D hD
  | compl D hD ih =>
    have hsum := integral_add_compl hD hi
    rwa [ih, zero_add, hzero] at hsum
  | iUnion D hd hD ih =>
    rw [integral_iUnion hD hd hi.integrableOn]
    simp [ih]

theorem dense_cylinders (μ : Measure (I → ℝ)) [IsFiniteMeasure μ] :
    Dense (cylinders μ : Set (Lp ℂ 2 μ)) := by
  have ht : (cylinders μ).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
    intro v hv
    change v = 0
    apply Lp.ext
    have hi := (Lp.memLp v).integrable (by norm_num)
    exact (Lp.ae_eq_zero_of_forall_setIntegral_eq_zero v (by norm_num) (by norm_num)
      (fun _ _ _ => hi.integrableOn) (fun U hu _ => annihilator hv U hu)).trans
        (Lp.coeFn_zero ℂ 2 μ).symm
  intro v
  change v ∈ (cylinders μ).topologicalClosure
  rw [ht]
  exact Submodule.mem_top

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection
