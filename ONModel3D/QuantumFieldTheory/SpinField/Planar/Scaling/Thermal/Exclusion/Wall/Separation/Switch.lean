module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Table

/-! Use a finite report of arbitrary angles to choose which fixed
magnetic score is read. Its integral is a sum of product tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {H R : ι → Set Site} {h : Realizes ν S p u Q}
  {I Ω : Type*} [MeasurableSpace Ω] {g : I → Annulus t} {B D : ι → Set Site}
  {ρ η : ι → Measure Spin} {M N : Measure Ω} {x : Ω → I → ℝ}
  {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {q : ι → Spin → α} {F : α → Decision I} {Y : α → Ω → ℝ}

def switched (h : Realizes ν S p u Q) (j : ι → ℕ) (g : I → Annulus t)
    (q : ι → Spin → α) (F : α → Decision I) (i : ι) (σ : Spin) :=
  ((F (q i σ)).pull g).lattice h (j i) σ

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
variable (h j g F) in
theorem switched_sum (q : ι → Spin → α) (i : ι) :
    switched h j g q F i =
      fun σ => ∑ a, {τ | q i τ = a}.indicator ((F a).pull g |>.lattice h (j i)) σ := by
  funext σ
  simp [switched,Set.indicator]

theorem switched_valid (h : Realizes ν S p u Q) (hS : IsRawField S)
    (hq : ∀ i, Measurable (q i)) (i : ι) : Valid (switched h j g q F i) := by
  refine ⟨?_,fun σ => ((F (q i σ)).pull g).lattice_bound h _ σ⟩
  rw [switched_sum]
  exact Finset.measurable_fun_sum _ fun a _ =>
    ((lattice_valid h hS ((F a).pull g) (j i)).1.indicator (hq i (measurableSet_singleton a)))

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem switched_on (hg : Supported h l j D g) (hq : ∀ᶠ i in l, DependsOn (q i) (D i)) :
    ∀ᶠ i in l, DependsOn (switched h j g q F i) (D i) := by
  filter_upwards [hq,eventually_all.mpr fun a => hg.decision (F a)] with i hi he σ τ hs
  unfold switched
  rw [hi hs]
  exact he _ hs

theorem switched_integral (h : Realizes ν S p u Q) (hS : IsRawField S)
    (hq : ∀ i, Measurable (q i)) (i : ι) (μ : Measure Spin) [IsFiniteMeasure μ] :
    (∫ σ, switched h j g q F i σ ∂μ) =
      ∑ a, ∫ σ in {σ | q i σ = a}, ((F a).pull g).lattice h (j i) σ ∂μ := by
  rw [switched_sum]
  have hm (a : α) : MeasurableSet {σ | q i σ = a} := hq i (measurableSet_singleton a)
  rw [integral_finsetSum _ fun a _ =>
    ((lattice_valid h hS ((F a).pull g) (j i)).int μ).indicator (hm a)]
  exact Finset.sum_congr rfl fun a _ => integral_indicator (hm a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
