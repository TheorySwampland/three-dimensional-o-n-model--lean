module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Tilted
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Average.Moment

/-!
# The conditional law on a finite graph

Given the spins of an observed set, the remaining spins have an
explicit law. The conditional covariance of the exponentials of two
planar fields is expressed by weighted readings, jointly continuous
in the observed spins and in both field strengths.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram Set
open StatisticalMechanics.LeeYang (prior)
open StatisticalMechanics.LayerBridge.Capacity
open NonGaussian.Bridge (vacuum)
open NonGaussian.Bridge.Prediction
open Cumulant
open scoped Topology ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (g : NonGaussian.Bridge.Graph I E) (S : Finset I)

/-- The conditional density of the free spins. -/
def lawDensity (ξ η : I → Spin 2) : ℝ := density g 1 (splice S η ξ) / fixedVacuum g S ξ 1

/-- The law of the free spins given the observed ones. -/
def law (ξ : I → Spin 2) : Measure (I → Spin 2) :=
  (prior I 2).withDensity fun η => ENNReal.ofReal (lawDensity g S ξ η)

omit [Fintype I] in
theorem splice_left (ξ : I → Spin 2) : Continuous fun η => splice S η ξ :=
  (continuous_splice S).comp (show Continuous fun η : I → Spin 2 => (η, ξ) by fun_prop)

theorem lawDensity_cont (ξ : I → Spin 2) : Continuous (lawDensity g S ξ) :=
  ((density_one g).comp (splice_left S ξ)).div_const _

theorem lawDensity_nonneg (ξ η : I → Spin 2) : 0 ≤ lawDensity g S ξ η :=
  div_nonneg (density_pos g 1 _).le (fixed_pos g S ξ 1).le

theorem law_integral (ξ : I → Spin 2) (F : (I → Spin 2) → ℝ) :
    (∫ η, F η ∂law g S ξ) =
      (∫ η, F η * density g 1 (splice S η ξ) ∂prior I 2) / fixedVacuum g S ξ 1 := by
  rw [law, integral_withDensity_eq_integral_toReal_smul
    (lawDensity_cont g S ξ).measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (.of_forall fun η => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (lawDensity_nonneg g S ξ η), smul_eq_mul, lawDensity]
  ring

instance law_probability (ξ : I → Spin 2) : IsProbabilityMeasure (law g S ξ) := by
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((lawDensity_cont g S ξ).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (.of_forall (lawDensity_nonneg g S ξ))]
  simp only [lawDensity]
  rw [integral_div]
  change ENNReal.ofReal (fixedVacuum g S ξ 1 / fixedVacuum g S ξ 1) = 1
  rw [div_self (fixed_pos g S ξ 1).ne', ENNReal.ofReal_one]

/-- A conditional mean is a mean under the law. -/
theorem law_mean (ξ : I → Spin 2) (F : (I → Spin 2) → ℝ) :
    (∫ η, F (splice S η ξ) ∂law g S ξ) = mean g S F ξ := law_integral g S ξ _

theorem tame {F : (I → Spin 2) → ℝ} (hF : Continuous F) (ξ : I → Spin 2) :
    Tame fun η => F (splice S η ξ) := by
  obtain ⟨c, hc⟩ := (isCompact_range hF.norm).bddAbove
  exact ⟨(hF.comp (splice_left S ξ)).measurable, c, fun η => hc ⟨_, rfl⟩⟩

/-- A real planar field on the spins. -/
def plane (h : I → Fin 2 → ℝ) (σ : I → Spin 2) : ℝ := ∑ i, ∑ c, h i c * coord c i σ

omit [DecidableEq I] in
theorem plane_cont (h : I → Fin 2 → ℝ) : Continuous (plane h) := by
  unfold plane coord
  fun_prop

omit [DecidableEq I] in
theorem field_one (h : I → Fin 2 → ℝ) (σ : I → Spin 2) : field h 1 σ = plane h σ := by
  simp [field, plane]

/-- An unnormalized conditional reading in two fields. -/
def reading (h k : I → Fin 2 → ℝ) (F : (I → Spin 2) → ℝ) (ξ : I → Spin 2) (u v : ℝ) : ℝ :=
  fixedMoment g S ξ fun σ => F σ * Real.exp (u * plane h σ + v * plane k σ)

theorem reading_cont (h k : I → Fin 2 → ℝ) {F : (I → Spin 2) → ℝ} (hF : Continuous F) :
    Continuous fun p : (I → Spin 2) × ℝ × ℝ => reading g S h k F p.1 p.2.1 p.2.2 := by
  have hh := plane_cont h
  have hk := plane_cont k
  have hd := density_one g
  have hs : Continuous fun q : ((I → Spin 2) × ℝ × ℝ) × (I → Spin 2) => splice S q.2 q.1.1 :=
    (continuous_splice S).comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))
  refine continuousOn_univ.mp (continuousOn_integral_of_compact_support (μ := prior I 2)
    (f := fun (p : (I → Spin 2) × ℝ × ℝ) η => F (splice S η p.1) *
      Real.exp (p.2.1 * plane h (splice S η p.1) + p.2.2 * plane k (splice S η p.1)) *
        density g 1 (splice S η p.1)) isCompact_univ ?_
    (fun _ z _ hz => (hz (Set.mem_univ z)).elim))
  have e₁ := hF.comp hs
  have e₂ := hh.comp hs
  have e₃ := hk.comp hs
  have e₄ := hd.comp hs
  simp only [Function.comp_def] at e₁ e₂ e₃ e₄
  exact ((e₁.mul (Real.continuous_exp.comp (((continuous_fst.comp (continuous_snd.comp
    continuous_fst)).mul e₂).add ((continuous_snd.comp (continuous_snd.comp
      continuous_fst)).mul e₃)))).mul e₄).continuousOn

theorem reading_value (h k : I → Fin 2 → ℝ) (F : (I → Spin 2) → ℝ) (ξ : I → Spin 2) (u v : ℝ) :
    value (law g S ξ) (fun η => plane h (splice S η ξ)) (fun η => plane k (splice S η ξ))
      (fun η => F (splice S η ξ)) u v = reading g S h k F ξ u v / fixedVacuum g S ξ 1 :=
  law_mean g S ξ fun σ => F σ * Real.exp (u * plane h σ + v * plane k σ)

theorem reading_pos (h k : I → Fin 2 → ℝ) (ξ : I → Spin 2) (u v : ℝ) :
    0 < reading g S h k (fun _ => 1) ξ u v := by
  have hp := value_pos (law g S ξ) (tame S (plane_cont h) ξ) (tame S (plane_cont k) ξ) u v
  rw [reading_value g S h k (fun _ => 1)] at hp
  exact (div_pos_iff_of_pos_right (fixed_pos g S ξ 1)).mp hp

/-- The tilted covariance with both weights. -/
def joint (h k : I → Fin 2 → ℝ) (ξ : I → Spin 2) (u v : ℝ) : ℝ :=
  reading g S h k (fun σ => plane h σ * plane k σ) ξ u v -
    reading g S h k (plane h) ξ u v / reading g S h k (fun _ => 1) ξ u v *
      reading g S h k (plane k) ξ u v

theorem joint_eq (h k : I → Fin 2 → ℝ) (ξ : I → Spin 2) (u v : ℝ) :
    value (law g S ξ) (fun η => plane h (splice S η ξ)) (fun η => plane k (splice S η ξ))
      (fun _ => 1) u v * tiltedCov (law g S ξ) (fun η => plane h (splice S η ξ))
        (fun η => plane k (splice S η ξ)) u v = joint g S h k ξ u v / fixedVacuum g S ξ 1 := by
  have hp := (reading_pos g S h k ξ u v).ne'
  have hv := (fixed_pos g S ξ 1).ne'
  rw [tiltedCov, reading_value g S h k (fun _ => 1), reading_value g S h k (plane h),
    reading_value g S h k (plane k), reading_value g S h k (fun σ => plane h σ * plane k σ), joint]
  field_simp

theorem joint_cont (h k : I → Fin 2 → ℝ) :
    Continuous fun p : (I → Spin 2) × ℝ × ℝ => joint g S h k p.1 p.2.1 p.2.2 :=
  (reading_cont g S h k ((plane_cont h).mul (plane_cont k))).sub
    (((reading_cont g S h k (plane_cont h)).div (reading_cont g S h k continuous_const)
      fun p => (reading_pos g S h k p.1 p.2.1 p.2.2).ne').mul
        (reading_cont g S h k (plane_cont k)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer
end
