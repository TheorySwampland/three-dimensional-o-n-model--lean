module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.BondPlane
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.TimePlane
public import ONModel3D.StatisticalMechanics.PhaseDiagram.IsotropicLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.StrongMixing

/-! All reflected half-spaces for one law. The geometric argument only
needs common periodic limits. Isotropic uniqueness, when available, is
one sufficient criterion for this identification. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation
  (IsReflectionPositiveState ReflectionPositive axisReflection diagonalReflection)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeTimeReflection)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

theorem timeReflection_of_axis
    (ha : ReflectionPositive ν.toMeasure {x | 0 ≤ 2 * x 0} (axisReflection 0 0)) :
    HasTimeReflection ν := by
  intro r A hc hr
  let S : Set Site := {x ∈ box r | 0 < x 0}
  have hf : S.Finite := (box r).finite_toSet.subset fun _ hx => hx.1
  have hi := ha S hf (fun x hx => by
    change 0 ≤ 2 * x 0
    have := hx.2
    omega) A ⟨hc.measurable,hc.memLp_of_hasCompactSupport (.of_compactSpace _),
      fun _ _ h => hr _ _ (fun x hx ht => h x ⟨hx,ht⟩)⟩
  have he : axisReflection 0 0 = ⇑latticeTimeReflection := by
    funext x i
    by_cases h : i = 0 <;> simp [axisReflection,latticeTimeReflection,h]
  rw [he] at hi
  exact hi.trans_eq (integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _))

theorem reflectionPositive_of_periodic
    (ht : IsTranslationInvariant ν) (hp : IsPureGibbsState β ν) (hg : IsGibbsState β ν)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {t : ℕ → ℝ} (hn : ∀ᶠ k in atTop, 0 ≤ t k)
    (hu : Tendsto (fun k => torusState N (t k) (dyadicProjection (φ k))) atTop (𝓝 ν))
    (hd : ∀ i j : Fin 3, i ≠ j → ∀ ε : ℤ, (ε = 1 ∨ ε = -1) →
      ∃ (ψ : ℕ → ℕ) (s : ℕ → ℝ), Tendsto ψ atTop atTop ∧
        Tendsto (fun k => torusState N (s k) (skewProjection (ψ k) i j ε)) atTop (𝓝 ν)) :
    IsReflectionPositiveState ν.toMeasure := by
  have hc := cubic_of_tendsto hu (Eventually.of_forall fun _ => cubic_torus N _ _)
  apply reflectionPositive_of_pure ht hp hg hc (axis_of_dyadic hφ hn hu ht)
  intro i j hij ε hε
  obtain ⟨ψ,s,hψ,h⟩ := hd i j hij ε hε
  exact diagonal_all_offsets ht hc i j hij ε hε (diagonal_of_skew i j ε hij hε hψ h)

/-- Stationary isotropic uniqueness identifies the two periodic geometries
without an assumption of uniqueness among all Gibbs laws. -/
theorem isotropic_reflections (h : UniqueIsotropic N β) (hb : 0 ≤ β) :
    HasCubicSymmetry (isotropicState N β) ∧
    (∀ i k, ReflectionPositive (isotropicState N β).toMeasure
      {x | k ≤ 2 * x i} (axisReflection i k)) ∧
    ∀ i j : Fin 3, i ≠ j → ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ∀ k : ℤ,
      ReflectionPositive (isotropicState N β).toMeasure
        {x | k ≤ x i + ε * x j} (diagonalReflection i j ε k) := by
  have ht := (isotropicState_spec N β).1
  have hu := h.tendsto_torus (l := atTop) (p := dyadicProjection)
    (tendsto_const_nhds (x := β)) eventually_injOn_dyadic
  have hc := cubic_of_tendsto hu (Eventually.of_forall fun _ => cubic_torus N _ _)
  refine ⟨hc,axis_of_dyadic (φ := id) tendsto_id (t := fun _ => β)
    (Eventually.of_forall fun _ => hb) hu ht,fun i j hij ε hε => ?_⟩
  have hs := h.tendsto_torus (l := atTop) (p := fun k => skewProjection k i j ε)
    (tendsto_const_nhds (x := β)) (eventually_injOn_skew i j ε hij hε)
  exact diagonal_all_offsets ht hc i j hij ε hε
    (diagonal_of_skew i j ε hij hε (φ := id) tendsto_id (t := fun _ => β) hs)

theorem reflectionPositive_of_isotropic (h : UniqueIsotropic N β) (hb : 0 ≤ β)
    (hp : IsPureGibbsState β (isotropicState N β)) :
    IsReflectionPositiveState (isotropicState N β).toMeasure := by
  obtain ⟨hc,ha,hd⟩ := isotropic_reflections h hb
  obtain ⟨ht,hg,_⟩ := isotropicState_spec N β
  exact reflectionPositive_of_pure ht hp hg hc ha hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
