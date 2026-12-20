module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Count
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Removing the surface and taking the right derivative in continuity/plane.md,
lines 7–18 and 26–45. Adapted from Critical.Tail.Layer.Derivative and
Critical.Tail.Layer.Pressure for a signed observable and a one-sided bound. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Plane

open Filter MeasureTheory
open scoped Topology
open QuantumFieldTheory.SpinField.Critical.Tail.Layer (area halfSide)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

theorem hasDerivAt_integral_log_one_add (μ : Measure X) [IsFiniteMeasure μ] (D : C(X, ℝ)) :
    HasDerivAt (fun t : ℝ => ∫ x, Real.log (1 + t * D x) ∂μ) (∫ x, D x ∂μ) 0 := by
  let F (t : ℝ) (x : X) := Real.log (1 + t * D x)
  let G (t : ℝ) (x : X) := D x / (1 + t * D x)
  let S := {t : ℝ | |t| * ‖D‖ < 1 / 2}
  have hs : S ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt (continuous_id.abs.mul continuous_const) continuous_const).mem_nhds
      (by change |(0 : ℝ)| * ‖D‖ < 1 / 2; norm_num)
  have hb (x : X) : |D x| ≤ ‖D‖ := (Real.norm_eq_abs _).symm.le.trans (D.norm_coe_le_norm x)
  have hl (t : ℝ) (ht : t ∈ S) (x : X) : 1 / 2 < 1 + t * D x := by
    have hz : |t * D x| < 1 / 2 := (abs_mul _ _).trans_lt
      ((mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)).trans_lt ht)
    linarith only [(abs_lt.mp hz).1]
  have hp (t : ℝ) (ht : t ∈ S) (x : X) : 0 < 1 + t * D x :=
    lt_trans (by norm_num) (hl t ht x)
  have hc (t : ℝ) (ht : t ∈ S) : Continuous (F t) :=
    (continuous_const.add (continuous_const.mul D.continuous)).log fun x => (hp t ht x).ne'
  have hg (x : X) (t : ℝ) (ht : t ∈ S) : ‖G t x‖ ≤ 2 * ‖D‖ := by
    unfold G
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hp t ht x), div_le_iff₀ (hp t ht x)]
    exact (hb x).trans ((show ‖D‖ = (2 * ‖D‖) * (1 / 2) by ring).le.trans
      (mul_le_mul_of_nonneg_left (hl t ht x).le (by positivity)))
  have hd (x : X) (t : ℝ) (ht : t ∈ S) : HasDerivAt (fun u => F u x) (G t x) t := by
    simpa only [F, G, one_mul] using
      (((hasDerivAt_id' t).mul_const (D x)).const_add (1 : ℝ)).log (hp t ht x).ne'
  have h₀ : G 0 = D := by funext x; simp [G]
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := G)
    (bound := fun _ => 2 * ‖D‖) hs
    (Eventually.mono hs fun t ht => (hc t ht).aestronglyMeasurable)
    ((hc 0 (mem_of_mem_nhds hs)).integrable_of_hasCompactSupport (.of_compactSpace _))
    (by rw [h₀]; exact D.continuous.aestronglyMeasurable)
    (Eventually.of_forall hg) (integrable_const _) (Eventually.of_forall hd)
  simpa only [h₀, F] using hi.2

theorem integral_nonpos_of_log_bound (μ : Measure X) [IsFiniteMeasure μ] (D : C(X, ℝ)) {C : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, (∫ x, Real.log (1 + t * D x) ∂μ) ≤ C * t ^ 2) :
    (∫ x, D x ∂μ) ≤ 0 := by
  have hd := (hasDerivAt_integral_log_one_add μ D).sub
    (((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul C)
  have hl := hd.tendsto_slope_zero_right
  simp [smul_eq_mul] at hl
  refine le_of_tendsto hl ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht (ht' : 0 < t)
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht').le (sub_nonpos.mpr ht)

theorem bulk_le {Q s : ℕ} {A D x b : ℝ} (hQ : Q = 2 ^ s)
    (h : ∀ k d : ℕ, Q + 3 ≤ halfSide k → 2 ^ (k + 2) = d * Q →
      (2 ^ (k + 2) : ℝ) * ((d * d : ℕ) : ℝ) * x ≤ A * area k Q +
        (((d * d : ℕ) : ℝ) * D + (2 ^ (k + 2) : ℝ) * ((d * d : ℕ) : ℝ) * b)) :
    x ≤ b := by
  by_contra! hx
  let B := A * 24 * (Q + 3 : ℝ) * (Q : ℝ) ^ 2 + D
  obtain ⟨j,hj⟩ := exists_nat_gt (B / (x - b))
  let k := j + Q + 3 + s
  let d := 2 ^ (j + Q + 3 + 2)
  have hk : Q + 3 ≤ halfSide k :=
    (show Q + 3 ≤ k + 1 by unfold k; omega).trans Nat.lt_two_pow_self.le
  have hd : 2 ^ (k + 2) = d * Q := by
    rw [show k + 2 = (j + Q + 3 + 2) + s by unfold k; omega, pow_add, ← hQ]
  have hd' : (2 : ℝ) ^ (k + 2) = (d : ℝ) * Q := by exact_mod_cast hd
  have hj' : (j : ℝ) < (2 : ℝ) ^ (k + 2) := by
    exact_mod_cast (show j ≤ k + 2 by unfold k; omega).trans_lt Nat.lt_two_pow_self
  have hbig := (div_lt_iff₀ (sub_pos.mpr hx)).mp (hj.trans hj')
  have he : A * area k Q + ((d * d : ℕ) : ℝ) * D = ((d * d : ℕ) : ℝ) * B := by
    unfold area B
    rw [hd', Nat.cast_mul]
    ring
  have hp : 0 < ((d * d : ℕ) : ℝ) := by unfold d; positivity
  linarith only [h k d hk hd, he, mul_lt_mul_of_pos_left hbig hp]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Plane
