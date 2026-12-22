module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Radius.Beta
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop.Basic
public import Mathlib.MeasureTheory.Integral.Pi

/-! The independent residual radii used in `switch/background.md`.
At the deleted vertex the radius is zero. Elsewhere a vertex with
no exposed pair has radius one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Radius

open MeasureTheory Set Loop

/-- The normalized radius distribution with the given number of exposed pairs. -/
def radial : ℕ → Measure ℝ
  | 0 => Measure.dirac 1
  | h+1 => (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
      (fun x => ENNReal.ofReal (density h x))

instance radial_probability (h : ℕ) : IsProbabilityMeasure (radial h) := by
  cases h with
  | zero => rw [radial]; infer_instance
  | succ h =>
    have hi : IntegrableOn (density h) (Ioc 0 1) :=
      (continuous_density h).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] density h :=
      (ae_restrict_mem measurableSet_Ioc).mono fun _ hx => density_nonneg h hx
    have ht := density_moment h 0
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_add] at ht
    constructor
    rw [radial, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi hn, ht, Finset.prod_eq_one, ENNReal.ofReal_one]
    exact fun _ _ => div_self (by positivity)

theorem radial_support (h : ℕ) : ∀ᵐ p ∂radial h, p ∈ Icc (0 : ℝ) 1 := by
  cases h with
  | zero => simp [radial]
  | succ h =>
    rw [radial, ae_withDensity_iff (continuous_density h).measurable.ennreal_ofReal]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp _
    exact Ioc_subset_Icc_self hp

theorem radial_moment (h n : ℕ) :
    (∫ p, p ^ n ∂radial h) =
      ∏ k ∈ Finset.range h, 2 * ((k : ℝ) + 1) / (n + 2 * ((k : ℝ) + 1)) := by
  cases h with
  | zero => simp [radial]
  | succ h =>
    rw [radial, integral_withDensity_eq_integral_toReal_smul
      (continuous_density h).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)), ← density_moment]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
    rw [ENNReal.toReal_ofReal (density_nonneg h hp), smul_eq_mul]

variable {I : Type} [DecidableEq I]

def marginal (y : I) (d : List (I × I)) (v : I) : Measure ℝ :=
  if v = y then Measure.dirac 0 else radial (degreeNat v d / 2)

instance marginal_probability (y : I) (d : List (I × I)) (v : I) :
    IsProbabilityMeasure (marginal y d v) := by
  unfold marginal
  split <;> infer_instance

theorem marginal_support (y : I) (d : List (I × I)) (v : I) :
    ∀ᵐ p ∂marginal y d v, p ∈ Icc (0 : ℝ) 1 := by
  unfold marginal
  split
  · simp
  · exact radial_support _

variable [Fintype I]

/-- Independent radii conditional on the exposed list of edges. -/
def law (y : I) (d : List (I × I)) : Measure (I → ℝ) := Measure.pi (marginal y d)

instance law_probability (y : I) (d : List (I × I)) : IsProbabilityMeasure (law y d) := by
  unfold law
  infer_instance

theorem support (y : I) (d : List (I × I)) : ∀ᵐ p ∂law y d, 0 ≤ p ∧ p ≤ 1 := by
  have hs : ∀ᵐ p ∂law y d, ∀ v, p v ∈ Icc (0 : ℝ) 1 :=
    ae_all_iff.mpr fun v =>
      (measurePreserving_eval (marginal y d) v).quasiMeasurePreserving.tendsto_ae.eventually
        (marginal_support y d v)
  exact hs.mono fun _ hp => ⟨fun v => (hp v).1, fun v => (hp v).2⟩

theorem killed (y : I) (d : List (I × I)) : ∀ᵐ p ∂law y d, p y = 0 := by
  have hz : ∀ᵐ x ∂marginal y d y, x = 0 := by simp [marginal]
  exact (measurePreserving_eval (marginal y d) y).quasiMeasurePreserving.tendsto_ae.eventually hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Radius
end
