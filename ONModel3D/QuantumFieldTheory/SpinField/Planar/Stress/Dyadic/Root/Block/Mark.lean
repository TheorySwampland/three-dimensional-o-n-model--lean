module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Product
public import Mathlib.Probability.Independence.Integration

/-! Independent private inputs in the comparison of separated
blocks. Spins are held fixed while the independent records are
averaged. The spin law itself need not have independent blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open StatisticalMechanics

namespace Block

open ProbabilityTheory NonGaussian

variable {Ω : Type} [MeasurableSpace Ω]

structure Marks (π : Measure Ω) (c : Site) (L : ℕ) (S : Finset Site)
    (F : Site → Ω → Observable) (ξ : ℝ) : Prop where
  measurable : ∀ v ∈ S, Measurable (Function.uncurry (F v))
  range : ∀ v ∈ S, ∀ η σ, F v η σ ∈ Set.Icc (0 : ℝ) 1
  support : ∀ v ∈ S, ∀ η, DependsOn (F v η)
    (move (center c L v) (box (5 * width L)) : Set Site)
  independent : ∀ σ, iIndepFun (fun i : ↥S => fun η => F i η σ) π
  small : ∀ v ∈ S, (∫ σ, ∫ η, F v η σ ∂π
    ∂(law (center c L v) (5 * width L)).toMeasure) ≤ ξ

def average (π : Measure Ω) (F : Site → Ω → Observable) (v : Site) : Observable :=
  fun σ => ∫ η, F v η σ ∂π

variable {π : Measure Ω} {c : Site} {L : ℕ}
    {S : Finset Site} {F : Site → Ω → Observable} {ξ : ℝ}

theorem Marks.nonneg (h : Marks π c L S F ξ) {v : Site} (hv : v ∈ S)
    (σ : SpinConfiguration 2) : 0 ≤ average π F v σ :=
  integral_nonneg fun η => (h.range v hv η σ).1

theorem Marks.factor (h : Marks π c L S F ξ) (σ : SpinConfiguration 2) :
    (∫ η, ∏ v ∈ S, F v η σ ∂π) = ∏ v ∈ S, |average π F v σ| := by
  have hm (i : ↥S) : Measurable (fun η => F i η σ) :=
    (h.measurable i i.property).comp measurable_prodMk_right
  have he : (∏ v ∈ S, |average π F v σ|) = ∏ v ∈ S, average π F v σ :=
    Finset.prod_congr rfl fun _ hv => abs_of_nonneg (h.nonneg hv σ)
  rw [he]
  simp only [← Finset.prod_coe_sort S]
  exact (h.independent σ).integral_fun_prod_eq_prod_integral fun i =>
    (hm i).aestronglyMeasurable

theorem Marks.bounded [IsProbabilityMeasure π] (h : Marks π c L S F ξ) {v : Site}
    (hv : v ∈ S) : IsBoundedObservable (average π F v) := by
  refine ⟨((h.measurable v hv).stronglyMeasurable.integral_prod_left'
    (μ := π)).measurable,1,?_⟩
  intro σ
  have hb : ∀ᵐ η ∂π, ‖F v η σ‖ ≤ 1 := by
    filter_upwards with η
    rw [Real.norm_eq_abs,abs_of_nonneg (h.range v hv η σ).1]
    exact (h.range v hv η σ).2
  simpa only [average,Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const hb

theorem Marks.localize (h : Marks π c L S F ξ) {v : Site} (hv : v ∈ S) :
    DependsOn (average π F v) (move (center c L v) (box (5 * width L)) : Set Site) :=
  fun _ _ he => integral_congr_ae (.of_forall fun η => h.support v hv η he)

theorem marked_all {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (π : Measure Ω)
      [IsProbabilityMeasure π] (L : ℕ) (c : Site) (S : Finset Site),
      (S : Set Site).Pairwise (fun i j => 64 < ‖i - j‖) →
      ∀ (F : Site → Ω → Observable) (ξ : ℝ), Marks π c L S F ξ →
      (∫ σ, ∫ η, ∏ v ∈ S, F v η σ ∂π ∂ν.toMeasure) ≤ (C * ξ) ^ S.card := by
  obtain ⟨C,hC,h⟩ := comparison hν ht
  refine ⟨C,hC,?_⟩
  intro Ω mΩ π hπ L c S hS F ξ hF
  simp_rw [hF.factor]
  refine (h L c S hS (average π F) (fun _ hv => hF.bounded hv)
    (fun _ hv => hF.localize hv)).trans ?_
  refine le_trans ?_ (Finset.prod_const (s := S) (C * ξ)).le
  refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg hC.le
    (integral_nonneg fun _ => abs_nonneg _)) ?_
  intro v hv
  apply mul_le_mul_of_nonneg_left _ hC.le
  simp_rw [abs_of_nonneg (hF.nonneg hv _)]
  exact hF.small v hv

theorem marked {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (π : Measure Ω) [IsProbabilityMeasure π] :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (c : Site) (S : Finset Site),
      (S : Set Site).Pairwise (fun i j => 64 < ‖i - j‖) →
      ∀ (F : Site → Ω → Observable) (ξ : ℝ), Marks π c L S F ξ →
      (∫ σ, ∫ η, ∏ v ∈ S, F v η σ ∂π ∂ν.toMeasure) ≤ (C * ξ) ^ S.card := by
  obtain ⟨C,hC,h⟩ := marked_all hν ht
  exact ⟨C,hC,h π⟩

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
