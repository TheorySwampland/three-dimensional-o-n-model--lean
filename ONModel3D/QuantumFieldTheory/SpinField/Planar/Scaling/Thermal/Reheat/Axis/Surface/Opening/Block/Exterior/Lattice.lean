module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Exterior.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair

/-! A full exterior test is unchanged by the interior update.
The square-root gain applies both in first and second moments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Exterior

open Critical Stress.Fixed Stress.Fixed.Construction
open MeasureTheory ProbabilityTheory Filter
open Recovery.Smooth.Exterior (Pair square_integrable)

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {r s : ℕ} {X Y : Observable} {M N C : ℝ}

private theorem pair_update (hν : Detect.Row β ν)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (hy : DependsOn Y (box (s-1) : Set Site)ᶜ) (hx : (∫ σ, X σ ∂ν.toMeasure) = 0) :
    covariance X Y ν.toMeasure =
      ∫ σ, Detect.gibbsAverage β (box (s-1)) X σ * Y σ ∂ν.toMeasure := by
  have hm {F : Observable} (h : IsBoundedObservable F) : MemLp F 2 ν.toMeasure :=
    (memLp_two_iff_integrable_sq h.1.aestronglyMeasurable).mpr (square_integrable ν h)
  rw [covariance_eq_sub (hm hX) (hm hY),hx,zero_mul,sub_zero]
  symm
  apply Detect.integral_gibbsAverage_mul hν.gibbs hX hY
  intro σ η
  refine hy fun x he => ?_
  have hh : x ∉ box (s-1) := he
  simp only [fillRegion,dite_eq_right hh]

private theorem of_wall (hν : Detect.Row β ν)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (hy : DependsOn Y (box (s-1) : Set Site)ᶜ) (hx : (∫ σ, X σ ∂ν.toMeasure) = 0)
    (hM : ∀ σ, |X σ| ≤ 2*M) (hN : ∀ σ, |Y σ| ≤ N)
    (hC : 0 ≤ C) (hc : wallMean β ν X s ≤ C * (2*M)) :
    Pair ν.toMeasure X Y M N (4*C) := by
  have hm := (abs_nonneg _).trans (hM (exterior 0))
  have hn := (abs_nonneg _).trans (hN (exterior 0))
  have hu := Detect.bounded_update (β := β) hX (box (s-1))
  rw [Pair,pair_update hν hX hY hy hx]
  constructor
  · have he : |∫ σ, Detect.gibbsAverage β (box (s-1)) X σ * Y σ ∂ν.toMeasure| ≤
        wallMean β ν X s * N := by
      rw [wallMean,← integral_mul_const]
      refine abs_integral_le_integral_abs.trans (integral_mono
        ((hu.mul hY).integrable ν).abs ((hu.integrable ν).abs.mul_const _) ?_)
      intro σ
      dsimp only
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hN σ) (abs_nonneg _)
    refine he.trans (mul_le_mul_of_nonneg_right (hc.trans ?_) hn)
    nlinarith only [mul_nonneg hC hm]
  have hv := OrderedPhase.Wick.abs_integral_mul_le_sqrt
    (square_integrable ν hu) (square_integrable ν hY)
  have hsq := (square (β := β) ν s hX hM).trans (mul_le_mul_of_nonneg_left hc hm)
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) hv 2).trans ?_
  rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hsq.trans_eq (by ring)) (integral_nonneg fun _ => sq_nonneg _)

theorem lattice :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Detect.Row β ν →
      ∀ r s : ℕ, 1 ≤ r → 2*r ≤ s →
      ∀ (X Y : Observable) (M N : ℝ), Measurable X → Measurable Y →
      DependsOn X (box r : Set Site) → DependsOn Y (box (s-1) : Set Site)ᶜ →
      (∀ σ, |X σ| ≤ M) → (∀ σ, |Y σ| ≤ N) →
        Pair ν.toMeasure X Y M N (C * Real.sqrt ((r:ℝ) / s)) := by
  obtain ⟨C,hC,hc⟩ := centered
  refine ⟨4*C,by positivity,?_⟩
  intro β ν hν r s hr hs X Y M N hX hY hx hy hM hN
  let a := ∫ σ, X σ ∂ν.toMeasure
  let F : Observable := fun σ => X σ - a
  have hb : IsBoundedObservable X := ⟨hX,M,hM⟩
  have ha : |a| ≤ M := by
    refine abs_integral_le_integral_abs.trans ?_
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (hb.integrable ν).abs (integrable_const _) hM
  have hf (σ) : |F σ| ≤ 2*M :=
    (abs_sub _ _).trans ((add_le_add (hM σ) ha).trans_eq (two_mul M).symm)
  have hF : IsBoundedObservable F := ⟨hX.sub measurable_const,2*M,hf⟩
  have h₀ : (∫ σ, F σ ∂ν.toMeasure) = 0 := by
    simp only [F,integral_sub (hb.integrable ν) (integrable_const a),integral_const,
      probReal_univ,one_smul,a,sub_self]
  have hloc : DependsOn F (box r : Set Site) := fun _ _ he => congrArg (· - a) (hx he)
  have h := of_wall hν hF ⟨hY,N,hN⟩ hy h₀ hf hN (by positivity)
    (hc β ν hν r s hr hs F hF hloc h₀ (2*M) hf)
  rw [Pair] at h ⊢
  simp only [F,covariance_sub_const_left (hb.integrable ν),mul_assoc] at h ⊢
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Exterior
