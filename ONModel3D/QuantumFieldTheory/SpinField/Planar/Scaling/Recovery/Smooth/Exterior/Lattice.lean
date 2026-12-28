module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Wall
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import ONModel3D.StatisticalMechanics.GibbsLimit

/-!
# Correlation with an arbitrary exterior reading

The radius of the exterior observation has no upper bound. Resampling
against the original exterior spins gives both an absolute estimate
and one with a second moment on the exterior.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior

open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open MeasureTheory ProbabilityTheory Filter
open StatisticalMechanics (free_isGibbs)

variable {Ω : Type*} [MeasurableSpace Ω]

def Pair (μ : Measure Ω) (X Y : Ω → ℝ) (M N C : ℝ) : Prop :=
  |covariance X Y μ| ≤ C * M * N ∧
    covariance X Y μ ^ 2 ≤ C * M^2 * (∫ σ, Y σ ^ 2 ∂μ)

theorem Pair.mono {μ : Measure Ω} {X Y : Ω → ℝ} {M N C D : ℝ}
    (h : Pair μ X Y M N C) (hM : 0 ≤ M) (hN : 0 ≤ N) (hc : C ≤ D) :
    Pair μ X Y M N D :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hM) hN),
   h.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
     (integral_nonneg fun _ => sq_nonneg _))⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {r s : ℕ} {X Y : Observable} {M N C : ℝ}

private theorem pair_update (hν : IsFreeBoundaryState betaChi ν)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (hy : DependsOn Y (box (s-1) : Set Site)ᶜ) (hx : (∫ σ, X σ ∂ν.toMeasure) = 0) :
    covariance X Y ν.toMeasure =
      ∫ σ, gibbsAverage (box (s-1)) X σ * Y σ ∂ν.toMeasure := by
  have hm {F : Observable} (h : IsBoundedObservable F) : MemLp F 2 ν.toMeasure :=
    (memLp_two_iff_integrable_sq h.1.aestronglyMeasurable).mpr (square_integrable ν h)
  rw [covariance_eq_sub (hm hX) (hm hY),hx,zero_mul,sub_zero]
  symm
  apply integral_gibbsAverage_mul (free_isGibbs hν) hX hY
  intro σ η
  refine hy fun x he => ?_
  have hh : x ∉ box (s-1) := he
  simp only [fillRegion,dite_eq_right hh]

private theorem of_wall (hν : IsFreeBoundaryState betaChi ν)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (hy : DependsOn Y (box (s-1) : Set Site)ᶜ) (hx : (∫ σ, X σ ∂ν.toMeasure) = 0)
    (hM : ∀ σ, |X σ| ≤ 2*M) (hN : ∀ σ, |Y σ| ≤ N)
    (hC : 0 ≤ C) (hc : wallReading ν X s ≤ C * (2*M)) :
    Pair ν.toMeasure X Y M N (4*C) := by
  have hm := (abs_nonneg _).trans (hM (exterior 0))
  have hn := (abs_nonneg _).trans (hN (exterior 0))
  have hu := hX.gibbsAverage (box (s-1))
  rw [Pair,pair_update hν hX hY hy hx]
  constructor
  · have he : |∫ σ, gibbsAverage (box (s-1)) X σ * Y σ ∂ν.toMeasure| ≤
        wallReading ν X s * N := by
      rw [wallReading,← integral_mul_const]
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
  have hsq := (square ν s hX hM).trans (mul_le_mul_of_nonneg_left hc hm)
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) hv 2).trans ?_
  rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hsq.trans_eq (by ring)) (integral_nonneg fun _ => sq_nonneg _)

theorem lattice (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ s : ℕ, 2*r ≤ s →
      ∀ (X Y : Observable) (M N : ℝ), Measurable X → Measurable Y →
      DependsOn X (box r : Set Site) → DependsOn Y (box (s-1) : Set Site)ᶜ →
      (∀ σ, |X σ| ≤ M) → (∀ σ, |Y σ| ≤ N) →
        Pair ν.toMeasure X Y M N (C * Real.sqrt ((r:ℝ) / s)) := by
  obtain ⟨C,hC,hc⟩ := centered hν ht
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [hc] with r hr s hs X Y M N hX hY hx hy hM hN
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
    (hr s hs F hF hloc h₀ (2*M) hf)
  rw [Pair] at h ⊢
  simp only [F,covariance_sub_const_left (hb.integrable ν),mul_assoc] at h ⊢
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior
end
