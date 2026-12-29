module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Chart.Atom
import Mathlib.Tactic.Linarith

/-! The comparison with a continuum cylinder is needed only for a fixed table.
Its unweighted lattice mass tends to that same cylinder probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart

open Filter MeasureTheory Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open scoped Topology Classical
open Recovery.Block (Inside Generates)
open Recovery.Cell (Row read)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
  {α ι : Type} {l : Filter ι} {j : ι → ℕ} {V : α → Set (Point 2)}
  {b : α → ℕ → Recovery.Cut} {O : Set (Point 2)} {Z : ι → Reading} {C : ℝ}

def cell_event (b : α → ℕ → Recovery.Cut) (k : ℕ) (E : Set (α → Row k)) : Set (Field 2) :=
  {ω | (fun i => read (b i) k ω) ∈ E}

theorem grid_event (h : Realizes ν S p u Q) (b : α → ℕ → Recovery.Cut) (k n : ℕ)
    (E : Set (α → Row k)) (σ : Spin) :
    event (grid h b k n) E σ =
      (cell_event b k E).indicator (fun _ => (1:ℝ)) (Window.normalized h n σ) := by
  simp only [event,Set.indicator,cell_event,Set.mem_ofPred_eq]
  rfl

theorem grid_limit [Fintype α] (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hj : Tendsto j l atTop) (hb : ∀ i, Generates (V i) Q (b i))
    (k : ℕ) (E : Set (α → Row k)) :
    Tendsto (fun w => ∫ σ, event (grid h b k (j w)) E σ ∂vacuum)
      l (𝓝 (Q.toMeasure.real (cell_event b k E))) := by
  let d := fun ω => ∏ i, Recovery.Limit.weight (b i) k ω
  have hd : Continuous d :=
    continuous_finsetProd _ fun i _ => Recovery.Limit.continuous_weight (b i) k
  have hz : ∀ ω, 0 ≤ d ω := fun _ => Finset.prod_nonneg fun _ _ =>
    Recovery.Limit.weight_nonneg ..
  have hp : ∀ᵐ ω ∂Q.toMeasure, 0 < d ω := by
    filter_upwards [ae_all_iff.mpr fun i => Recovery.Block.Limit.weight_pos (hb i) k] with ω hh
    exact Finset.prod_pos fun i _ => hh i
  let D := cell_event b k E
  let f := D.indicator (fun _ => (1:ℝ))
  have he : MeasurableSet D :=
    (show Measurable fun ω => fun i => read (b i) k ω from
      Measurable.of_eval fun i => Recovery.Cell.measurable_read (b i) k)
      (Set.toFinite E).measurableSet
  have hc (ω : Field 2) (hw : 0 < d ω) : ContinuousAt f ω := by
    have hi (i : α) : 0 < Recovery.Limit.weight (b i) k ω := by
      by_contra! ht
      exact hw.ne' (Finset.prod_eq_zero (Finset.mem_univ i)
        (ht.antisymm (Recovery.Limit.weight_nonneg ..)))
    have hh : f =ᶠ[𝓝 ω] fun _ => f ω := by
      filter_upwards [eventually_all.mpr fun i => Recovery.Limit.locally_constant (hi i)] with ψ hψ
      have heq : (fun i => read (b i) k ψ) = fun i => read (b i) k ω := funext hψ
      simp only [f,D,Set.indicator,cell_event,Set.mem_ofPred_eq,heq]
    exact continuousAt_const.congr hh.symm
  have ht := Recovery.Limit.off_zero h.limit.1 hd hz hp
    (show Measurable f from measurable_const.indicator he) hc zero_le_one
    (fun ω => by by_cases hw : ω ∈ D <;> simp [f,hw])
  have hm : (∫ ω, f ω ∂Q.toMeasure) = Q.toMeasure.real D := by
    rw [integral_indicator he,setIntegral_const,smul_eq_mul,mul_one]
  rw [hm] at ht
  have hu : ν.toMeasure = vacuum := congrArg ProbabilityMeasure.toMeasure
    (StatisticalMechanics.free_unique hν NonGaussian.Threshold.free_at_chi)
  refine (ht.comp hj).congr' (.of_forall fun w => ?_)
  simp only [Function.comp_apply,grid_event]
  rw [← hu]
  exact integral_map (lattice_scaled hS (probeUnit ν S p) _).1.aemeasurable
    (show Measurable f from measurable_const.indicator he).aestronglyMeasurable

theorem finite_square (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hj : Tendsto j l atTop)
    (hu : ∀ (m : ℕ) (f : Fin m → SpinTest 2), (∀ i, Inside O (f i)) →
      ∀ E : Set (Fin m → ℝ), MeasurableSet E →
      (∀ᵐ ω ∂Q.toMeasure, ∀ᶠ y in 𝓝 (fun i => ω (f i)), y ∈ E ↔ (fun i => ω (f i)) ∈ E) →
      ∀ η > (0:ℝ), ∀ᶠ w in l,
        (∫ σ, Z w σ * E.indicator (fun _ => (1:ℝ)) (fun i => Window.normalized h (j w) σ (f i))
          ∂vacuum)^2 ≤ C * Q.toMeasure.real {ω | (fun i => ω (f i)) ∈ E} + η) :
    FiniteSquare h l j O Z C := by
  intro α _ V b hv hb k E η hη
  have hs := hu _ (tests b k) (tests_inside hv hb k) (decideGrid b k ⁻¹' E)
    ((measurable_decideGrid b k) (Set.toFinite E).measurableSet)
    (stable_grid hb E) (η/2) (half_pos hη)
  have hm := (grid_limit h hν hS hj hb k E).const_mul C
  have hh := hm.eventually_const_lt (sub_lt_self _ (half_pos hη))
  filter_upwards [hs,hh] with w hw hw'
  simp only [Set.indicator,Set.mem_preimage,decideGrid_apply] at hw
  change (∫ σ, Z w σ * event (grid h b k (j w)) E σ ∂vacuum)^2 ≤
    C * Q.toMeasure.real (cell_event b k E) + η/2 at hw
  linarith only [hw,hw']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart
end
