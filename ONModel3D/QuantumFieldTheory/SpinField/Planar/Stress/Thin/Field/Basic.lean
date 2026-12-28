module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Definition

/-! # Basic properties of the local pin density -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

namespace Field

theorem continuous_applyPins (D S T : Finset Site) (t : Circle) :
    Continuous (fun p : SpinConfiguration 2 × Pattern 2 D => applyPins D S T t p.1 p.2) := by
  refine continuous_pi fun i => ?_
  by_cases hs : i.val ∈ S
  · simp only [applyPins, ite_eq_left hs]
    exact continuous_const
  by_cases ht : i.val ∈ T
  · simp only [applyPins, ite_eq_right hs, ite_eq_left ht]
    exact (continuous_apply _).comp continuous_fst
  · simp only [applyPins, ite_eq_right hs, ite_eq_right ht]
    exact (continuous_apply i).comp continuous_snd

theorem continuous_mass (D S T : Finset Site) (t : Circle) :
    Continuous (mass D S T t) := by
  let f (σ : SpinConfiguration 2) (η : Pattern 2 D) :=
    ONModel3D.weight betaChi D 0 (applyPins D S T t σ η)
  have h : Continuous f.uncurry := (continuous_weight betaChi D 0).comp
    (continuous_applyPins D S T t)
  change Continuous (fun σ => ∫ η, f σ η ∂reference 2 D)
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := reference 2 D) h isCompact_univ

private theorem mean_pos {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] (m : Measure X) [IsProbabilityMeasure m]
    {f : X → ℝ} (hc : Continuous f) (hp : ∀ x, 0 < f x) : 0 < ∫ x, f x ∂m := by
  refine (integral_pos_iff_support_of_nonneg_ae (μ := m)
    (Eventually.of_forall fun x => (hp x).le)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).mpr ?_
  rw [show Function.support f = Set.univ from Set.eq_univ_of_forall fun x => (hp x).ne',
    measure_univ]
  exact zero_lt_one

theorem mass_pos (D S T : Finset Site) (t : Circle) (σ : SpinConfiguration 2) :
    0 < mass D S T t σ :=
  mean_pos (reference 2 D) ((continuous_weight betaChi D 0).comp
    ((continuous_applyPins D S T t).comp (continuous_const.prodMk continuous_id)))
    fun _ => Real.exp_pos _

theorem mass_depends (D S T : Finset Site) (t : Circle) :
    DependsOn (mass D S T t) (T : Set Site) := by
  intro σ τ h
  have he : applyPins D S T t σ = applyPins D S T t τ := by
    funext η i
    by_cases ht : i.val ∈ T
    · simp only [applyPins, ite_eq_left ht, h i.val ht]
    · simp only [applyPins, ite_eq_right ht]
  rw [mass, mass, he]

theorem raw_pos (s : ℕ) (c : Site) (S : Finset Site) (t : Circle) (σ : SpinConfiguration 2) :
    0 < raw s c S t σ := div_pos (mass_pos _ _ _ _ _) (mass_pos _ _ _ _ _)

theorem continuous_raw (s : ℕ) (c : Site) (S : Finset Site) (t : Circle) :
    Continuous (raw s c S t) :=
  (continuous_mass _ _ _ _).div (continuous_mass _ _ _ _) fun _ => (mass_pos _ _ _ _ _).ne'

variable (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (c : Site)
  (S : Finset Site) (t : Circle)

theorem integral_raw_pos : 0 < ∫ ω, raw s c S t ω ∂ν.toMeasure :=
  mean_pos ν.toMeasure (continuous_raw _ _ _ _) (raw_pos _ _ _ _)

end Field

open Thin.Field

variable (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (c : Site)
  (S : Finset Site) (t : Circle)

theorem pin_pos (σ : SpinConfiguration 2) : 0 < pin ν s c S t σ :=
  div_pos (raw_pos _ _ _ _ _) (integral_raw_pos _ _ _ _ _)

theorem continuous_pin : Continuous (pin ν s c S t) :=
  (continuous_raw _ _ _ _).div_const _

theorem integral_pin : (∫ σ, pin ν s c S t σ ∂ν.toMeasure) = 1 := by
  unfold pin
  rw [integral_div, div_self (integral_raw_pos _ _ _ _ _).ne']

theorem pin_depends_wall : DependsOn (pin ν s c S t) (wall s c : Set Site) := by
  intro σ τ h
  unfold pin raw
  rw [mass_depends (outer s c) S (wall s c) t h, mass_depends (outer s c) ∅ (wall s c) t h]

theorem pin_depends : DependsOn (pin ν s c S t) (outer s c : Set Site) := by
  intro σ τ h
  exact pin_depends_wall ν s c S t fun x hx =>
    h x ((show wall s c ⊆ outer s c from Finset.map_subset_map.mpr Finset.sdiff_subset) hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
