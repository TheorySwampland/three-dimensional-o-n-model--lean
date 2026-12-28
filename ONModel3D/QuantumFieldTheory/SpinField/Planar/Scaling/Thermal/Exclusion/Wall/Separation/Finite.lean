module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Localize

/-! A finite-valued magnetic label can approximate a real prediction.
Its lattice distance from each fixed score has the same limit as the
distance in the magnetic record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι Γ I : Type*} [Fintype Γ] [MeasurableSpace Γ]
  [MeasurableSingletonClass Γ] {l : Filter ι} {j : ι → ℕ} {t : ℝ} {B D : ι → Set Site}
  {h : Realizes ν S p u Q} {g : I → Annulus t} {b : (I → ℝ) → Γ} {L : ι → Spin → Γ}

private theorem by_level {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → Γ} (ha : Measurable a) {X : Γ → Ω → ℝ} (hx : ∀ k, Integrable (X k) μ) :
    (∑ k, ∫ ω in {ω | a ω = k}, X k ω ∂μ) = ∫ ω, X (a ω) ω ∂μ := by
  have hm (k) : MeasurableSet {ω | a ω = k} := ha (measurableSet_singleton k)
  have he (k) := integral_indicator (μ := μ) (f := X k) (hm k)
  simp_rw [← he]
  rw [← integral_finsetSum Finset.univ (fun k _ => (hx k).indicator (hm k))]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  change (∑ k, {z | a z = k}.indicator (X k) ω) = X (a ω) ω
  rw [Finset.sum_eq_single_of_mem (a ω) (Finset.mem_univ _)
    (fun k _ hk => Set.indicator_of_notMem hk.symm _),
    Set.indicator_of_mem (show ω ∈ {y | a y = a ω} from rfl)]

private theorem fixed_distance (c : ℝ) (hc : c ∈ Set.Icc (0:ℝ) 1) (G : Decision I) :
    ∃ F : Decision I, ∀ x, F.read x = |c - G.read x| := by
  let C : Decision I := ⟨0,Fin.elim0,ContinuousMap.const _ c,fun _ => hc⟩
  have hC (x) : C.read x = c := rfl
  refine ⟨C.difference G zero_lt_one,fun x => ?_⟩
  rw [Decision.read_difference,hC,div_one,min_eq_right]
  apply abs_le.mpr
  constructor <;> linarith only [hc.1,hc.2,(G.bound x).1,(G.bound x).2]

theorem Table.distance (ha : Table h l j g L b) (hS : IsRawField S)
    {f : Γ → ℝ} (hf : ∀ k, f k ∈ Set.Icc (0:ℝ) 1) (G : Decision I) :
    Tendsto (fun i => loss vacuum (f ∘ L i) ((G.pull g).lattice h (j i))) l
      (𝓝 (∫ x, |f (b x) - G.read x| ∂record g Q)) := by
  choose F hF using fun k => fixed_distance _ (hf k) G
  have ht := tendsto_finsetSum Finset.univ (fun k _ => ha.mixed k (F k))
  rw [by_level ha.measurable (fun k => (F k).first (record g Q))] at ht
  simp_rw [hF] at ht
  refine ht.congr fun i => ?_
  rw [by_level (ha.observed i)
    (fun k => (lattice_valid h hS ((F k).pull g) (j i)).int vacuum)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  exact hF (L i σ) ((Annulus.read t (Window.normalized h (j i) σ)) ∘ g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
