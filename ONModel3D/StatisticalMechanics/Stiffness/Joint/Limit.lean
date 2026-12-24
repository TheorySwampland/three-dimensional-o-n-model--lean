module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Factor
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Field
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Transform
public import NonGaussianQFT.GaussianMoment

/-! Convergence of all moments of the joint field along all scales. Every ultrafilter
of scales gives limiting moments with the same system of identities, and these
identities fix every moment. No subsequence remains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory ProbabilityTheory
open QuantumFieldTheory.SpinField.OrderedPhase (Scale newtonPair)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (gaussianReal_zero_moment_add_two)
open scoped Topology NNReal

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {y : SpinSpace N} {κ c m a : ℝ}

/-- Along every ultrafilter of scales tending to infinity the moments of the joint
field converge to the moments of a system. -/
def HasSystems (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (T : SpinSpace N →L[ℝ] SpinSpace N) (y : SpinSpace N) (κ c m : ℝ) : Prop :=
  ∀ U : Ultrafilter Scale, (U : Filter Scale) ≤ atTop →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra ℝ 𝒜) (S : System 𝒜 κ c m),
      (∀ v, Compact v → ∀ n : ℕ, Tendsto (fun r => ∫ σ,
        jointField β T (magnetization ν) y r v σ ^ n ∂ν.toMeasure) U
          (𝓝 (S.mean (S.field v ^ n)))) ∧
      ∀ v w, Compact v → Compact w → Tendsto (fun r => ∫ σ,
        jointField β T (magnetization ν) y r v σ * jointField β T (magnetization ν) y r w σ
          ∂ν.toMeasure) U (𝓝 (S.mean (S.field v * S.field w)))

/-- The covariance of the scaled spin component. -/
def HasSpinPair (ν : ProbabilityMeasure (SpinConfiguration N)) (y : SpinSpace N) (a : ℝ) : Prop :=
  ∀ f g : RealTest, Tendsto (fun r : Scale => ∫ σ, spinField (magnetization ν) y r f σ *
    spinField (magnetization ν) y r g σ ∂ν.toMeasure) atTop (𝓝 (a * newtonPair f g))

theorem compact_spin {f : RealTest} (hf : HasCompactSupport (⇑f)) : Compact (spin f) := by
  intro b
  cases b with
  | none => simpa only [spin_none] using hf
  | some i =>
    rw [spin_some]
    exact HasCompactSupport.zero

theorem jointField_spin (v : SpinSpace N) (r : Scale) (f : RealTest) :
    jointField β T v y r (spin f) = spinField v y r f := by
  funext σ
  have h : currentField β T r (fun i => spin f (some i)) σ = 0 := by
    simp only [currentField, spin_some, zero_apply, zero_mul, tsum_zero, Finset.sum_const_zero,
      mul_zero]
  rw [jointField, h, zero_add, spin_none]

theorem System.pair_spins {𝒜 : Type} [CommRing 𝒜] [Algebra ℝ 𝒜] {S : System 𝒜 κ c m}
    {U : Ultrafilter Scale} (hU : (U : Filter Scale) ≤ atTop) (hs : HasSpinPair ν y a)
    (h : ∀ v w, Compact v → Compact w → Tendsto (fun r => ∫ σ,
      jointField β T (magnetization ν) y r v σ * jointField β T (magnetization ν) y r w σ
        ∂ν.toMeasure) U (𝓝 (S.mean (S.field v * S.field w)))) (f g : RealTest)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    S.mean (S.field (spin f) * S.field (spin g)) = a * newtonPair f g := by
  have h1 := h _ _ (compact_spin hf) (compact_spin hg)
  simp only [jointField_spin] at h1
  exact tendsto_nhds_unique h1 ((hs f g).mono_left hU)

variable (hS : HasSystems β ν T y κ c m) (ha : HasSpinPair ν y a)

include hS ha

/-- The covariance of two joint fields. -/
theorem HasSystems.tendsto_pair {v w : Test} (hv : Compact v) (hw : Compact w) :
    Tendsto (fun r => ∫ σ, jointField β T (magnetization ν) y r v σ *
      jointField β T (magnetization ν) y r w σ ∂ν.toMeasure) atTop
        (𝓝 (covariance κ c m a v w)) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  obtain ⟨𝒜, _, _, S, _, h⟩ := hS U hU
  rw [← System.pair_joint (S := S) (fun h hh f hf => S.curl_spin hh hf)
    (System.pair_spins hU ha h) hv hw]
  exact h v w hv hw

theorem HasSystems.covariance_nonneg {v : Test} (hv : Compact v) : 0 ≤ covariance κ c m a v v :=
  ge_of_tendsto' (hS.tendsto_pair ha hv hv) fun _ => integral_nonneg fun _ => mul_self_nonneg _

/-- The variance of a joint field as a nonnegative number. -/
def variance (κ c m a : ℝ) (v : Test) : ℝ≥0 := (covariance κ c m a v v).toNNReal

/-- Every moment converges to the moment of the centered Gaussian law. -/
theorem HasSystems.tendsto_moment {v : Test} (hv : Compact v) (n : ℕ) :
    Tendsto (fun r => ∫ σ, jointField β T (magnetization ν) y r v σ ^ n ∂ν.toMeasure) atTop
      (𝓝 (∫ x, x^n ∂gaussianReal 0 (variance κ c m a v))) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  obtain ⟨𝒜, _, _, S, h1, h2⟩ := hS U hU
  obtain ⟨h3, h4⟩ := S.gaussian (System.pair_spins hU ha h2) hv
  have h5 : ((variance κ c m a v : ℝ≥0) : ℝ) = covariance κ c m a v v :=
    Real.coe_toNNReal _ (hS.covariance_nonneg ha hv)
  have h6 (n : ℕ) : S.mean (S.field v ^ n) = ∫ x, x^n ∂gaussianReal 0 (variance κ c m a v) := by
    induction n using Nat.twoStepInduction with
    | zero => simp [S.mean_one]
    | one => simpa only [pow_one, integral_id_gaussianReal] using h3
    | more n ih _ =>
      rw [h4, ih, gaussianReal_zero_moment_add_two, h5]
      ring
  rw [← h6]
  exact h1 v hv n

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
