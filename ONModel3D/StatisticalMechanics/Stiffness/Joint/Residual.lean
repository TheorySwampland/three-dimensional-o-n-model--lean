module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeFamily

/-! Subtracting the part of a current that is a function of the spin leaves a field
independent of the spin, continuity/ordered-current.md, (2). In terms of tests the
residual of `u` is the current test `u` with the spin test `(m/a) div u`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

variable {κ c m a : ℝ}

theorem currentPart_add (v w : Test) : currentPart (v + w) = currentPart v + currentPart w := rfl

theorem currentPart_smul (t : ℝ) (v : Test) : currentPart (t • v) = t • currentPart v := rfl

/-- The covariance of a linear combination of two tests. -/
theorem covariance_combine (s t : ℝ) (v w : Test) :
    covariance κ c m a (s • v + t • w) (s • v + t • w) = s^2 * covariance κ c m a v v +
      2 * (s * t) * covariance κ c m a v w + t^2 * covariance κ c m a w w := by
  have hd (u u' : Fin 3 → RealTest) : div (s • u + t • u') = s • div u + t • div u' := by
    have h := map_add divLinear (s • u) (t • u')
    rw [map_smul, map_smul] at h
    exact h
  have h0 : (s • v + t • w) none = s • v none + t • w none := rfl
  simp only [covariance, currentPart_add, currentPart_smul, hd, h0, dot_add_left, dot_add_right,
    dot_smul_left, dot_smul_right, newtonPair_add_left, newtonPair_add_right,
    newtonPair_smul_left, newtonPair_smul_right]
  rw [dot_comm (currentPart w) (currentPart v),
    newtonPair_symm (div (currentPart w)) (div (currentPart v)), newtonPair_symm (w none) (v none)]
  ring

/-- The test of the current minus its part along the spin. -/
def residual (q : ℝ) (u : Fin 3 → RealTest) : Test := cur u + spin (q • div u)

theorem residual_none (q : ℝ) (u : Fin 3 → RealTest) : residual q u none = q • div u := by
  change cur u none + spin (q • div u) none = _
  rw [cur_none, spin_none, zero_add]

theorem currentPart_residual (q : ℝ) (u : Fin 3 → RealTest) : currentPart (residual q u) = u := by
  funext i
  change cur u (some i) + spin (q • div u) (some i) = _
  rw [cur_some, spin_some, add_zero]

theorem compact_residual (q : ℝ) {u : Fin 3 → RealTest} (hu : Compact u) :
    Compact (residual q u) := by
  intro b
  cases b with
  | none =>
    rw [residual_none]
    exact (compact_div hu).smul_left (f := fun _ => q)
  | some i =>
    have h : residual q u (some i) = u i := congrFun (currentPart_residual q u) i
    rw [h]
    exact hu i

theorem currentPart_spin (f : RealTest) : currentPart (spin f) = 0 := by
  funext i
  exact spin_some f i

/-- The covariance of two residuals. -/
theorem covariance_residual (h : a ≠ 0) (u w : Fin 3 → RealTest) :
    covariance κ c m a (residual (m/a) u) (residual (m/a) w) =
      κ * dot u w + (c - κ - m^2/a) * newtonPair (div u) (div w) := by
  simp only [covariance, currentPart_residual, residual_none, newtonPair_smul_left,
    newtonPair_smul_right]
  rw [newtonPair_symm (div w) (div u)]
  field_simp
  ring

/-- The residual is uncorrelated with every spin test. -/
theorem covariance_residual_spin (h : a ≠ 0) (u : Fin 3 → RealTest) (f : RealTest) :
    covariance κ c m a (residual (m/a) u) (spin f) = 0 := by
  have h0 : div (0 : Fin 3 → RealTest) = 0 := map_zero divLinear
  have h1 (g : RealTest) : newtonPair (0 : RealTest) g = 0 := by simp [newtonPair]
  have h2 : dot u 0 = 0 := by simp [dot]
  have h3 (g : RealTest) : newtonPair g (0 : RealTest) = 0 := by rw [newtonPair_symm, h1]
  simp only [covariance, currentPart_residual, residual_none, currentPart_spin, h0, h1, h2, h3,
    spin_none, newtonPair_smul_left]
  field_simp
  ring

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {y : SpinSpace N}

/-- In the limit the residual current and the spin are independent: their joint
exponential means factorize. -/
theorem HasSystems.tendsto_independent (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (hS : HasSystems β ν T y κ c m) (ha : HasSpinPair ν y a) (h0 : a ≠ 0)
    {u : Fin 3 → RealTest} (hu : Compact u) {f : RealTest} (hf : HasCompactSupport (⇑f)) (s t : ℝ) :
    Tendsto (fun r => ∫ σ, Real.exp (s * jointField β T (magnetization ν) y r (residual (m/a) u) σ +
      t * spinField (magnetization ν) y r f σ) ∂ν.toMeasure) atTop
        (𝓝 (Real.exp ((κ * dot u u + (c - κ - m^2/a) * newtonPair (div u) (div u)) * s^2 / 2) *
          Real.exp (a * newtonPair f f * t^2 / 2))) := by
  let v := residual (m/a) u
  have hv : Compact v := compact_residual _ hu
  have hw : Compact (s • v + t • spin f) := fun b =>
    ((hv b).smul_left (f := fun _ => s)).add ((compact_spin hf b).smul_left (f := fun _ => t))
  have h := hS.tendsto_exp hβ hν hT ha hw 1
  have h1 : covariance κ c m a (spin f) (spin f) = a * newtonPair f f := by
    have h2 : div (0 : Fin 3 → RealTest) = 0 := map_zero divLinear
    have h3 (g : RealTest) : newtonPair (0 : RealTest) g = 0 := by simp [newtonPair]
    have h4 : dot (0 : Fin 3 → RealTest) 0 = 0 := by simp [dot]
    simp only [covariance, currentPart_spin, h2, h3, h4, spin_none]
    ring
  rw [covariance_combine, covariance_residual h0, covariance_residual_spin h0, h1] at h
  rw [← Real.exp_add]
  have h5 : (s^2 * (κ * dot u u + (c - κ - m^2/a) * newtonPair (div u) (div u)) +
      2 * (s * t) * 0 + t^2 * (a * newtonPair f f)) * 1^2 / 2 =
      (κ * dot u u + (c - κ - m^2/a) * newtonPair (div u) (div u)) * s^2 / 2 +
        a * newtonPair f f * t^2 / 2 := by ring
  rw [h5] at h
  refine h.congr fun r => integral_congr_ae (ae_of_all _ fun σ => ?_)
  have h6 : jointField β T (magnetization ν) y r (s • v + t • spin f) σ =
      s * jointField β T (magnetization ν) y r v σ + t * spinField (magnetization ν) y r f σ := by
    have h7 := (jointLinear β T (magnetization ν) y r σ).map_add (s • v) (t • spin f)
    rw [map_smul, map_smul] at h7
    rw [← jointField_spin (β := β) (T := T)]
    exact h7
  simp only [h6, one_mul]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
