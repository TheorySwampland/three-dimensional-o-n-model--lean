module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Resistance
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.GCongr

/-! The means over doubling cubes are compared one scale at a time. If they tend
to zero then the second moment on the first cube is the energy over its side
times the square of a weighted sum of average resistances,
continuity/road.md section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open Filter
open scoped Topology

variable {s : ℕ} {D : LatticeBond → ℝ} {E K M : ℝ} {u : Site → ℝ}

theorem box_nonempty (s : ℕ) : (box s).Nonempty :=
  ⟨0, (Pressure.box_mem_iff _ _).mpr fun i => by simp⟩

theorem box_double (s : ℕ) : ((box (2*s)).card : ℝ) / (box s).card ≤ 8 := by
  have : (0:ℝ) < (box s).card := by exact_mod_cast (box_nonempty s).card_pos
  rw [div_le_iff₀ this, Pressure.box_card, Pressure.box_card]
  push_cast
  calc ((2*(2*s)+1:ℝ))^3 ≤ (2*(2*s+1))^3 := by gcongr; linarith
    _ = _ := by ring

/-- The contribution of one dyadic scale. -/
def dyadic (D : LatticeBond → ℝ) (s j : ℕ) : ℝ :=
  ((2:ℝ)^j) ^ (-(1/2):ℝ) * load D (2^j*s) ^ (1/3:ℝ)

theorem dyadic_nonneg (hD : ∀ e, 0 < D e) (s j : ℕ) : 0 ≤ dyadic D s j :=
  mul_nonneg (by positivity) (Real.rpow_nonneg (load_nonneg hD _) _)

private theorem scale_variance (hD : ∀ e, 0 < D e) (hs : 0 < s)
    (hE : ∀ F : Finset LatticeBond, ∑ e ∈ F, slope u e ^ 2 / D e ≤ E) (j : ℕ) :
    mean (box (2^j*s)) (fun x => (u x - mean (box (2^j*s)) u)^2) ≤
      121 * (E / s) * dyadic D s j ^ 2 := by
  refine (box_variance hD (by positivity) u (hE _)).trans_eq ?_
  have hL := load_nonneg hD (2^j*s)
  have hs' : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have h₁ : (((2:ℝ)^j) ^ (-(1/2):ℝ))^2 = ((2:ℝ)^j)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg_one]
    norm_num
  have h₂ : (load D (2^j*s) ^ (1/3:ℝ))^2 = load D (2^j*s) ^ (2/3:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL]
    norm_num
  rw [dyadic, mul_pow, h₁, h₂]
  push_cast
  field_simp

private theorem scale_step (hD : ∀ e, 0 < D e) (hs : 0 < s)
    (hE : ∀ F : Finset LatticeBond, ∑ e ∈ F, slope u e ^ 2 / D e ≤ E) (j : ℕ) :
    |mean (box (2^j*s)) u - mean (box (2^(j+1)*s)) u| ≤
      √(968 * (E / s)) * dyadic D s (j+1) := by
  let m := mean (box (2^(j+1)*s)) u
  have hE₀ : 0 ≤ E := by simpa using hE ∅
  have hd : box (2^j*s) ⊆ box (2^(j+1)*s) := by
    intro x hx
    rw [Pressure.box_mem_iff] at hx ⊢
    intro i
    have := hx i
    rw [pow_succ]
    push_cast at *
    have : (0:ℤ) ≤ 2^j*s := by positivity
    constructor <;> linarith
  have hcard : ((box (2^(j+1)*s)).card : ℝ) / (box (2^j*s)).card ≤ 8 := by
    have := box_double (2^j*s)
    rwa [show 2*(2^j*s) = 2^(j+1)*s by ring] at this
  have h : (mean (box (2^j*s)) u - m)^2 ≤ 968 * (E / s) * dyadic D s (j+1) ^ 2 := by
    rw [← mean_sub (box_nonempty _)]
    refine (mean_square_le _ _).trans ((mean_part (box_nonempty _) hd
      fun x _ => sq_nonneg _).trans ?_)
    have h := scale_variance hD hs hE (j+1)
    have h₀ : 0 ≤ mean (box (2^(j+1)*s)) fun x => (u x - m)^2 := mean_nonneg fun x _ => sq_nonneg _
    calc _ ≤ 8 * (121 * (E / s) * dyadic D s (j+1) ^ 2) := mul_le_mul hcard h h₀ (by norm_num)
      _ = _ := by ring
  have h' := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity), Real.sqrt_sq (dyadic_nonneg hD _ _)] at h'

/-- Every partial sum of the dyadic contributions is bounded by `K`. -/
theorem telescope_doubling (hD : ∀ e, 0 < D e) (hs : 0 < s)
    (hE : ∀ F : Finset LatticeBond, ∑ e ∈ F, slope u e ^ 2 / D e ≤ E)
    (hu : Tendsto (fun j : ℕ => mean (box (2^j*s)) u) atTop (𝓝 0))
    (hK : ∀ J, ∑ j ∈ Finset.range J, dyadic D s j ≤ K) :
    mean (box s) (fun x => u x ^ 2) ≤ 1089 * (E / s) * K^2 := by
  have hE₀ : 0 ≤ E := by simpa using hE ∅
  have hEs : 0 ≤ E / s := div_nonneg hE₀ (Nat.cast_nonneg s)
  have hK₀ : 0 ≤ K := by simpa using hK 0
  have hb := dyadic_nonneg hD s
  have hstep (J : ℕ) : |mean (box s) u - mean (box (2^J*s)) u| ≤
      √(968 * (E / s)) * ∑ j ∈ Finset.range J, dyadic D s (j+1) := by
    induction J with
    | zero => simp
    | succ _ ih =>
      rw [Finset.sum_range_succ, mul_add]
      exact (abs_sub_le _ _ _).trans (add_le_add ih (scale_step hD hs hE _))
  have hbound (J : ℕ) : |mean (box s) u - mean (box (2^J*s)) u| ≤ √(968 * (E / s)) * K := by
    refine (hstep J).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    have := hK (J+1)
    rw [Finset.sum_range_succ'] at this
    linarith [hb 0]
  have hlim : |mean (box s) u| ≤ √(968 * (E / s)) * K := by
    have ht := (tendsto_const_nhds (x := mean (box s) u)).sub hu |>.abs
    rw [sub_zero] at ht
    exact le_of_tendsto ht (Eventually.of_forall hbound)
  have hm : mean (box s) u ^ 2 ≤ 968 * (E / s) * K^2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hlim 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at this
  have hv := scale_variance hD hs hE 0
  rw [pow_zero, one_mul] at hv
  have hK₁ : dyadic D s 0 ≤ K := by simpa using hK 1
  have hv' := hv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hb 0) hK₁ 2) (by positivity))
  rw [mean_square (box_nonempty s)]
  linarith

/-- The same bound with the infinite sum. -/
theorem telescope_tsum (hD : ∀ e, 0 < D e) (hs : 0 < s)
    (hE : ∀ F : Finset LatticeBond, ∑ e ∈ F, slope u e ^ 2 / D e ≤ E)
    (hu : Tendsto (fun j : ℕ => mean (box (2^j*s)) u) atTop (𝓝 0))
    (hK : Summable (dyadic D s)) :
    mean (box s) (fun x => u x ^ 2) ≤ 1089 * (E / s) * (∑' j, dyadic D s j)^2 :=
  telescope_doubling hD hs hE hu fun _ => hK.sum_le_tsum _ fun j _ => dyadic_nonneg hD s j

/-- The means tend to zero when the sums of squares grow at most linearly. -/
theorem mean_tendsto (hs : 0 < s)
    (h : ∀ᶠ j : ℕ in atTop, ∑ x ∈ box (2^j*s), u x ^ 2 ≤ M * (2^j*s)) :
    Tendsto (fun j : ℕ => mean (box (2^j*s)) u) atTop (𝓝 0) := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hb : ∀ᶠ j : ℕ in atTop, |mean (box (2^j*s)) u| ≤ √(M * (1/2)^j) := by
    filter_upwards [h] with j hj
    refine Real.abs_le_sqrt ((mean_square_le _ u).trans ?_)
    have hc : (0:ℝ) < (box (2^j*s)).card := by exact_mod_cast (box_nonempty _).card_pos
    have ht : (1:ℝ) ≤ 2^j*s := by
      calc (1:ℝ) = 1*1 := by ring
        _ ≤ _ := mul_le_mul (one_le_pow₀ (by norm_num)) hs' zero_le_one (by positivity)
    have hM : 0 ≤ M := by
      by_contra hn
      push Not at hn
      have : 0 ≤ ∑ x ∈ box (2^j*s), u x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    have hv : (2^j*s:ℝ)*2^j ≤ (box (2^j*s)).card := by
      rw [Pressure.box_card]
      push_cast
      have h₁ : (2:ℝ)^j ≤ 2^j*s := le_mul_of_one_le_right (by positivity) hs'
      generalize (2^j*s:ℝ) = t at *
      calc t*2^j ≤ t*t := mul_le_mul_of_nonneg_left h₁ (by linarith)
        _ ≤ (2*t+1)^2 := by nlinarith
        _ ≤ (2*t+1)^3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [mean, div_le_iff₀ hc]
    refine hj.trans ?_
    have h₂ := mul_le_mul_of_nonneg_left hv (mul_nonneg hM (by positivity : (0:ℝ) ≤ (1/2)^j))
    refine le_trans (le_of_eq ?_) h₂
    have : (1/2:ℝ)^j * 2^j = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(M * (2^j*s))) * this
  refine squeeze_zero_norm' hb ?_
  have ht : Tendsto (fun j : ℕ => M * (1/2:ℝ)^j) atTop (𝓝 (M * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul M
  have := ht.sqrt
  simpa using this

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
