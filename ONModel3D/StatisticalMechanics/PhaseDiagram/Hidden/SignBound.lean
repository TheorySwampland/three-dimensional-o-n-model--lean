module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Kernel

/-! One-site sign comparison in continuity/mirror.md, lines 18–25,
for the hidden plane in continuity/resample.md, line 138. At fixed
amplitudes the two sign laws factor. The first has nonnegative mean
and the second coordinate is bounded in absolute value by one. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open MeasureTheory
open scoped unitInterval
open QuantumFieldTheory.SpinField.Critical
open Activation (Record pr)
open AxialComparison (signCount signCount_pos radius_nonneg otherBlock)
open Amplitude (value w w_pos w_eq coupling coupling_nonneg powers vertex vertex_eval
  profile profile_in profile_out length length_le length_nonneg coordinate inside
  first_sample second_sample weight_pattern pattern fixed direction continuous_direction
  integral_direction circleZ circleZ_pos regenerate updateSample continuous_updateSample
  continuous_circleWeight continuous_coordinate prior)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (numerator numerator_nonneg)
open Sign (Assignment)

variable {N : ℕ+} {i j : Fin N} {D : Finset Site} {x : Site} {β : ℝ} {U : Record i j}

private theorem sum_value_nonneg (hβ : 0 ≤ β) (D : Finset Site) {u : Site → ℝ}
    (hu : 0 ≤ u) (x : Site) : 0 ≤ ∑ b : Assignment D, value u b x * w β u b := by
  have h := numerator_nonneg Finset.univ (powers D) (coupling β D u)
    (fun e _ => coupling_nonneg hβ D hu e) (vertex D x)
  simp only [numerator,← w_eq,vertex_eval] at h
  refine (mul_nonneg (hu x) h).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [value]; ac_rfl

private theorem sign_sum_bound (hij : i ≠ j) (hβ : 0 ≤ β) (hx : x ∈ D)
    (τ : SpinConfiguration N) (hτ : ∀ y ∉ D, 0 ≤ (τ y).val i) (hp : pr i j τ = U)
    (t : ↥D → I) :
    |∑ b, ∑ c, (coordinate i (Amplitude.sample hij τ (inside D U) t b c) x *
      coordinate j (Amplitude.sample hij τ (inside D U) t b c) x) *
      weight β D (fun y => (τ y).val) (pattern hij (inside D U) t b c)| ≤
    ∑ b, ∑ c, coordinate i (Amplitude.sample hij τ (inside D U) t b c) x *
      weight β D (fun y => (τ y).val) (pattern hij (inside D U) t b c) := by
  let u := profile (length U) (coordinate i τ) t
  let v := profile (length U) (coordinate j τ) (otherBlock t)
  have hu : 0 ≤ u := by
    intro y
    unfold u
    by_cases hy : y ∈ D
    · rw [profile_in _ _ _ hy]
      exact mul_nonneg (length_nonneg U _) (radius_nonneg _ _)
    · rw [profile_out _ _ _ hy]
      exact hτ y hy
  have hv (c : Assignment D) : |value v c x| ≤ 1 := by
    unfold v
    rw [value,abs_mul,Replacement.abs_signAt,mul_one,profile_in _ _ _ hx,
      abs_of_nonneg (mul_nonneg (length_nonneg U x) (radius_nonneg _ _))]
    exact (mul_le_of_le_one_right (length_nonneg U x)
      (Real.sqrt_le_one.mpr ((otherBlock t) ⟨x,hx⟩).property.2)).trans (length_le U x)
  have he : Amplitude.extend τ (inside D U) = U := by
    funext a
    by_cases ha : a ∈ D <;> simp [Amplitude.extend,inside,ha,hp]
  let r := fixed β D U
  have ha (b c : Assignment D) :
      value u b x * value v c x * (r * (w β u b * w β v c)) =
        value u b x * w β u b * (value v c x * (r * w β v c)) := by ac_rfl
  have hb (b c : Assignment D) :
      value u b x * (r * (w β u b * w β v c)) =
        value u b x * w β u b * (r * w β v c) := by ac_rfl
  simp only [first_sample,second_sample,weight_pattern,he]
  change |∑ b : Assignment D, ∑ c : Assignment D,
      value u b x * value v c x * (r * (w β u b * w β v c))| ≤
    ∑ b : Assignment D, ∑ c : Assignment D, value u b x * (r * (w β u b * w β v c))
  simp only [ha,hb,← Finset.mul_sum,← Finset.sum_mul]
  have hn := sum_value_nonneg hβ D hu x
  rw [abs_mul,abs_of_nonneg hn]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hn
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have hr : 0 ≤ r * w β v c := mul_nonneg (Real.exp_pos _).le (w_pos _ _ _).le
  rw [abs_mul,abs_of_nonneg hr]
  exact mul_le_of_le_one_left hr (hv c)

theorem regenerate_cross_le (hij : i ≠ j) (hβ : 0 ≤ β) (hx : x ∈ D)
    (τ : SpinConfiguration N) (hτ : ∀ y ∉ D, 0 ≤ (τ y).val i) (hp : pr i j τ = U) :
    |regenerate hij β D U τ (fun ξ => (ξ x).val i * (ξ x).val j)| ≤
      regenerate hij β D U τ (fun ξ => (ξ x).val i) := by
  let W := inside D U
  let A (k : Fin N) (z : ↥D → Circle) := (updateSample hij τ W z x).val k
  let K (z : ↥D → Circle) := weight β D (fun y => (τ y).val) (Charge.joined (↥D) hij (W,z))
  have hc (k : Fin N) : Continuous (A k) :=
    ((continuous_apply x).comp (continuous_coordinate k)).comp (continuous_updateSample hij τ W)
  have hw : Continuous K := continuous_circleWeight hij β τ W
  have hf : Continuous (fun z => A i z * A j z * K z) := ((hc i).mul (hc j)).mul hw
  have hg : Continuous (fun z => A i z * K z) := (hc i).mul hw
  change |(∫ z, A i z * A j z * K z ∂XY.product (↥D)) / circleZ hij β τ W| ≤
    (∫ z, A i z * K z ∂XY.product (↥D)) / circleZ hij β τ W
  have hz := circleZ_pos hij β τ W
  rw [abs_div,abs_of_pos hz]
  refine div_le_div_of_nonneg_right ?_ hz.le
  apply le_of_mul_le_mul_left _ (signCount_pos (↥D))
  have he (a : ℝ) : signCount (↥D) * |a| = |signCount (↥D) * a| := by
    rw [abs_mul,abs_of_pos (signCount_pos (↥D))]
  rw [he,integral_direction hf,integral_direction hg,← Real.norm_eq_abs]
  have hi : Integrable (fun t : ↥D → I => ∑ b, ∑ c, A i (direction t b c) * K (direction t b c))
      (prior D) := (continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun c _ =>
        hg.comp (continuous_direction b c)).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine norm_integral_le_of_norm_le hi (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs]
  exact sign_sum_bound hij hβ hx τ hτ hp t

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
