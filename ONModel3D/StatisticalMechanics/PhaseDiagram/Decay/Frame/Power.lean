module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Axis
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain.Mixture
import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.ChargeBound
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Law

/-! The two-point function of the `k`-th power of a planar coordinate is at least
the power `k ^ 2` of the ordinary one. At fixed coordinates transverse to the plane
the phases form a ferromagnetic XY model, the radii are at most one and Jensen's
inequality removes the conditioning. This replaces twoplane/current.md under
quadratic growth. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame

open Filter MeasureTheory
open Growth (table table_replicate)
open Growth.Chain
open QuantumFieldTheory.SpinField.Critical.Charge
open QuantumFieldTheory.SpinField.Critical.Charge.Needle
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem radii_replicate {T : Type} [AddCommGroup T] (π : Site →+ T) (u : T → Disc i j)
    (k : ℕ) (x : Site) : radii π u (.replicate k x) = discRadius (u (π x)) ^ k := by
  simp [radii]

theorem character_replicate {T : Type} [AddCommGroup T] (π : Site →+ T) (k : ℕ) (x y : Site) :
    character π (.replicate k x) / character π (.replicate k y) =
      (XY.evaluation (π x) / XY.evaluation (π y)) ^ k := by
  simp [character, div_pow]

theorem torus_power_le {T : Type} [AddCommGroup T] [Fintype T] (h : i ≠ j) (hβ : 0 ≤ β)
    (π : Site →+ T) {k : ℕ} (hk : 0 < k) (x y : Site) :
    table i j (torusState N β π) (.replicate 1 x) (.replicate 1 y) ^ (k ^ 2) ≤
      table i j (torusState N β π) (.replicate k x) (.replicate k y) := by
  let D := discProduct i j T
  let ρ : (T → Disc i j) → ℝ := density β π
  have hρ : Continuous ρ := continuous_density i j β π
  let μ := D.withDensity fun u => ENNReal.ofReal (ρ u)
  have hint (f : (T → Disc i j) → ℝ) : ∫ u, f u ∂μ = ∫ u, ρ u * f u ∂D := by
    rw [integral_withDensity_eq_integral_toReal_smul hρ.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [ENNReal.toReal_ofReal (density_nonneg β π u), smul_eq_mul, ρ]
  have hone : ∫ u, ρ u ∂D = 1 := by
    have h₀ := table_torus h β π 0 0
    rw [Growth.table_zero] at h₀
    refine Eq.trans (integral_congr_ae (.of_forall fun u => ?_)) h₀.symm
    simp [radii, character, XY.fourier_one, ρ]
  have : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ .univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
      (hρ.integrable_of_hasCompactSupport (.of_compactSpace _))
      (.of_forall fun u => density_nonneg β π u), hone, ENNReal.ofReal_one]⟩
  let r (u : T → Disc i j) := discRadius (u (π x)) * discRadius (u (π y))
  let A (n : ℕ) (u : T → Disc i j) := XY.fourier (phaseEdge π) (phaseCoupling β π u)
    ((XY.evaluation (π x) / XY.evaluation (π y)) ^ n)
  have hr : Continuous r := ((continuous_discRadius i j).comp (continuous_apply (π x))).mul
    ((continuous_discRadius i j).comp (continuous_apply (π y)))
  have hA (n : ℕ) : Continuous (A n) := ((continuous_coupling _ _).comp (continuous_phase i j β π)).div
    ((continuous_partition _).comp (continuous_phase i j β π)) fun _ => (XY.partition_pos _ _ _).ne'
  have hd (u : Disc i j) : discRadius u ≤ 1 := by
    refine (sq_le_one_iff₀ (discRadius_nonneg _)).mp ?_
    rw [discRadius_sq]
    exact sub_le_self _ (sq_nonneg _)
  have ht (n : ℕ) : table i j (torusState N β π) (.replicate n x) (.replicate n y) =
      ∫ u, r u ^ n * A n u ∂μ := by
    rw [table_torus h, hint]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [radii_replicate, character_replicate, r, A, ρ]
    ring
  have hp (n : ℕ) (u : T → Disc i j) : A n u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨XY.fourier_nonneg _ (phaseCoupling_nonneg hβ π u) _, XY.Current.fourier_le_one _ _ _⟩
  rw [ht, ht]
  simp only [pow_one]
  refine Length.integral_charge_bound μ hr.measurable (hA 1).measurable (hA k).measurable
    (.of_forall fun u => ⟨mul_nonneg (discRadius_nonneg _) (discRadius_nonneg _),
      (mul_le_of_le_one_right (discRadius_nonneg _) (hd _)).trans (hd _)⟩) (.of_forall (hp 1)) (.of_forall (hp k)) hk
    (.of_forall fun u => ?_)
  simp only [A, pow_one]
  exact XY.fourier_power_le _ (phaseCoupling_nonneg hβ π u) _ _

/-- The bound P3 for every power. -/
theorem charge_power_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {k : ℕ} (hk : 0 < k)
    (x : Site) : charge i j 1 ν x ^ (k ^ 2) ≤ charge i j k ν x := by
  have ht (n : ℕ) := table_limit h i j (.replicate n 0) (.replicate n x)
  have hl := le_of_tendsto_of_tendsto' ((ht 1).pow (k ^ 2)) (ht k) fun n =>
    torus_power_le hij h.pos.le (dyadicProjection n) hk 0 x
  rwa [table_replicate h.stationary, table_replicate h.stationary, sub_zero] at hl

/-- The amplitude of the second charge dominates the square of the ordinary one. -/
theorem axial_sq_le_double (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ) :
    axial i j ν R ^ 2 ≤ double i j ν R := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← pow_mul]
  exact charge_power_le h hij two_pos (axis R)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame
