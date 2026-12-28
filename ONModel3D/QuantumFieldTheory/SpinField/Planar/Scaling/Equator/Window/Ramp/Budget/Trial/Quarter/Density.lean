module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Rotate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Aligned
import ONModel3D.StatisticalMechanics.LayerChain.Marginal

/-! Window densities as pinned integrals on the free graph. The free
marginal is the normalized integral with the window held fixed. For an
aligned exterior the sites outside the resampled set are held as well.
Both identities hold at every pattern, since the densities are continuous. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Quarter

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge LayerBridge.Twist
open LayerBridge.Exterior (updates_kernel)
open LayerBridge.Surface (updates_iff)
open Stress.Fixed.Construction.WallGate (region mem_region region_disjoint induced sample
  continuous_sample sample_depends average_induced conditional_plus)

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {C D T Λ Ω : Finset Site}

/-- Extend a window pattern by aligned spins. -/
def spread (Ω : Finset Site) (y : Pattern 2 C) : Pattern 2 Ω :=
  fun i => if h : i.val ∈ C then y ⟨i.val, h⟩ else XY.axis

theorem continuous_spread : Continuous (spread (C := C) Ω) := by
  refine continuous_pi fun i => ?_
  by_cases h : i.val ∈ C
  · simp only [spread, dite_eq_left h]
    exact continuous_apply _
  · simp only [spread, dite_eq_right h]
    exact continuous_const

theorem sample_observe (h : C ⊆ Ω) (F : C(Pattern 2 C, ℝ)) (η : Pattern 2 Ω) :
    sample Ω (observe F) (XY.points ↥Ω η) = F (Finset.restrict₂ (π := fun _ => Spin 2) h η) := by
  rw [sample, Homeomorph.symm_apply_apply]
  refine congrArg F (funext fun i => ?_)
  exact dite_eq_left (h i.property)

/-- A continuous function of the window angles with the same tests is the
window density. -/
theorem density_eq (h : C ⊆ Ω) (hν : ResamplesWindow β C ν) {G : (↥Ω → Circle) → ℝ}
    (hG : Continuous G) (hd : ∀ z w, (∀ i ∈ region Ω C, z i = w i) → G z = G w)
    (ht : ∀ F : C(Pattern 2 C, ℝ), (∫ z, sample Ω (observe F) z * G z ∂XY.product ↥Ω) =
      ∫ σ, observe F σ ∂ν.toMeasure) (η : Pattern 2 Ω) :
    windowDensity 2 C (β, ν) (Finset.restrict₂ (π := fun _ => Spin 2) h η) =
      G (XY.points ↥Ω η) := by
  let g (y : Pattern 2 C) : ℝ := G (XY.points ↥Ω (spread Ω y))
  have hg : Continuous g := hG.comp ((XY.points ↥Ω).continuous.comp continuous_spread)
  have he (η : Pattern 2 Ω) : g (Finset.restrict₂ (π := fun _ => Spin 2) h η) =
      G (XY.points ↥Ω η) := by
    refine hd _ _ fun i hi => congrArg XY.point ?_
    exact dite_eq_left (mem_region.mp hi)
  have : (reference 2 C).IsOpenPosMeasure :=
    Measure.pi.isOpenPosMeasure fun _ : ↥C => sphereLaw 2
  have hw : ⇑(windowDensity 2 C (β, ν)) = g := by
    refine LayerChain.eq_of_density_tests (reference 2 C) (windowDensity 2 C (β, ν)).continuous hg
      fun F => ?_
    rw [← integral_windowDensity hν F, ← ht F,
      ← XY.integral_restrict_reference h (F := fun y => F y * g y) (F.continuous.mul hg),
      ← (XY.points_preserving ↥Ω).integral_comp (XY.points ↥Ω).measurableEmbedding]
    exact integral_congr_ae (.of_forall fun η => by simp only [sample_observe h, he])
  rw [hw, he]

theorem observe_depends (h : C ⊆ D) (F : C(Pattern 2 C, ℝ)) :
    DependsOn (observe F) (D : Set Site) := fun _ _ hh =>
  congrArg F (funext fun i => hh i.val (h i.property))

theorem free_density (h : neighborhood C ⊆ Λ) (hC : C ⊆ Λ) (o : ↥Λ) (η : Pattern 2 Λ) :
    windowDensity 2 C (β, XY.freeLaw β Λ) (Finset.restrict₂ (π := fun _ => Spin 2) hC η) =
      marginal (region Λ C) (induced β o Λ) (XY.points ↥Λ η) := by
  have hW : Continuous (induced β o Λ) := continuous_graphWeight _ _ _
  have hu : ResamplesWindow β C (XY.freeLaw β Λ) :=
    (updates_iff.mpr (integral_resample_of_interior β h 0 XY.aligned)).window
  refine density_eq hC hu (continuous_marginal _ hW) (fun z w hz => ?_) (fun F => ?_) η
  · exact congrArg (· / _) (pinned_congr _ _ hz)
  · rw [integral_marginal hW (continuous_sample (observe F).continuous) fun z w hz =>
      sample_depends hC (observe_depends (Finset.Subset.refl C) F) z w hz,
      average_induced β o (Finset.Subset.refl Λ) (observe F).continuous (observe_depends hC F)]
    rw [XY.freeLaw, integral_volumeLaw, integral_volumeLaw]
    refine congrArg (finiteExpectation β Λ 0) (funext fun ξ => observe_depends hC F fun x hx => ?_)
    have hx' : x ∈ Λ := hx
    simp only [fillRegion, dite_eq_left hx']

theorem plus_density (h : Disjoint T D) (hi : neighborhood D ⊆ T ∪ D) (hC : C ⊆ D)
    (o : ↥(T ∪ D)) (η : Pattern 2 (T ∪ D)) :
    windowDensity 2 C (β, XY.plusLaw β D)
        (Finset.restrict₂ (π := fun _ => Spin 2) (hC.trans Finset.subset_union_right) η) =
      given (region (T ∪ D) C) (region (T ∪ D) T) (induced β o (T ∪ D))
        (XY.points ↥(T ∪ D) η) 1 := by
  have hW : Continuous (induced β o (T ∪ D)) := continuous_graphWeight _ _ _
  have hs : Disjoint (region (T ∪ D) C) (region (T ∪ D) T) :=
    region_disjoint (h.symm.mono_left hC)
  have hCu : C ⊆ T ∪ D := hC.trans Finset.subset_union_right
  refine density_eq (G := fun z => given (region (T ∪ D) C) (region (T ∪ D) T) (induced β o (T ∪ D)) z 1)
    hCu (updates_kernel β hC XY.aligned).window ?_ (fun z w hz => ?_) (fun F => ?_) η
  · simp only [given, joint_comm hs]
    exact (continuous_joint _ _ hW 1).div_const _
  · refine congrArg (· / _) (pinned_congr _ _ fun i hi' => ?_)
    by_cases hc : i ∈ region (T ∪ D) C
    · simp only [fixAngles, ite_eq_left hc, hz i hc]
    · simp only [fixAngles, ite_eq_right hc]
  · rw [integral_given hs hW (continuous_sample (observe F).continuous) fun z w hz =>
      sample_depends hCu (observe_depends (Finset.Subset.refl C) F) z w hz]
    exact conditional_plus β h hi o (observe F).continuous (observe_depends hC F)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Quarter
end
