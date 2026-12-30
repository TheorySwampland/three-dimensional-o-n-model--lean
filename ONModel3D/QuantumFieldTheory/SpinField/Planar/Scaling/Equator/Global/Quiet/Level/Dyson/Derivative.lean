module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Dyson.Average
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Differentiating the exponential of an integrated reading in real
square space. A uniform pointwise bound on increments controls the
quadratic remainder before taking the square norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Dyson

open Asymptotics Filter MeasureTheory Real
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X F D : ℝ → Lp ℝ 2 μ} {c K : ℝ} {f : Ω → ℝ}

def primitive (X : ℝ → Lp ℝ 2 μ) (t : ℝ) : Lp ℝ 2 μ := ∫ s in 0..t, X s

theorem increment (hX : Continuous X) (hb : ∀ t, ∀ᵐ ω ∂μ, |X t ω| ≤ c) (r h : ℝ) :
    ∀ᵐ ω ∂μ, |primitive X (r+h) ω - primitive X r ω| ≤ |h| * c := by
  have he : (∫ s in r..(r+h), X s) = primitive X (r+h) - primitive X r :=
    eq_sub_iff_add_eq.mpr ((add_comm _ _).trans
      (intervalIntegral.integral_add_adjacent_intervals (hX.intervalIntegrable 0 r)
        (hX.intervalIntegrable r (r+h))))
  have hi := integral_ae_bound hX hb r (r+h)
  rw [he,add_sub_cancel_left] at hi
  filter_upwards [hi,Lp.coeFn_sub (primitive X (r+h)) (primitive X r)] with ω hw hω
  rwa [hω,Pi.sub_apply] at hw

private theorem quadratic {a b m h x : ℝ} (hab : |b-a| ≤ |h| * c)
    (h₁ : |h| * c ≤ 1) (hk : |exp a * m| ≤ K) :
    |exp b * m - exp a * m - h * (x * (exp a * m))| ≤
      (|h| * c)^2 * |exp a * m| + K * |b-a-h*x| := by
  have h₂ := norm_exp_sub_one_sub_id_le (show ‖b-a‖ ≤ 1 by
    rw [Real.norm_eq_abs]; exact hab.trans h₁)
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h₂
  have he : exp (b-a) * exp a = exp b := by rw [← exp_add,sub_add_cancel]
  rw [show exp b * m - exp a * m - h * (x * (exp a * m)) =
    (exp (b-a)-1-(b-a)) * (exp a*m) + exp a*m * (b-a-h*x) by rw [← he]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (exp a*m) (b-a-h*x)]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (h₂.trans (pow_le_pow_left₀ (abs_nonneg _) hab _)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hk (abs_nonneg _))

theorem exponential_deriv (hX : Continuous X) (hb : ∀ t, ∀ᵐ ω ∂μ, |X t ω| ≤ c)
    (hF : ∀ t, ⇑(F t) =ᵐ[μ] fun ω => exp (primitive X t ω) * f ω) (r : ℝ)
    (hK : 0 ≤ K) (hk : ∀ᵐ ω ∂μ, |F r ω| ≤ K) {d : Lp ℝ 2 μ}
    (hd : ⇑d =ᵐ[μ] fun ω => X r ω * F r ω) : HasDerivAt F d r := by
  have hi : HasDerivAt (primitive X) (X r) r :=
    intervalIntegral.integral_hasDerivAt_right (hX.intervalIntegrable 0 r)
      (hX.stronglyMeasurableAtFilter _ _) hX.continuousAt
  have h₁ := (isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by decide)).const_mul_left (c^2 * ‖F r‖)
  have h₂ := (hasDerivAt_iff_isLittleO_nhds_zero.mp hi).norm_left.const_mul_left K
  have he : ∀ᶠ h : ℝ in 𝓝 0, |h| * c ≤ 1 :=
    ((continuous_id.abs.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (show |(0:ℝ)| * c < 1 by simp))).mono fun _ h => h.le
  refine hasDerivAt_iff_isLittleO_nhds_zero.mpr (IsLittleO.of_bound fun ε hε => ?_)
  filter_upwards [(h₁.add h₂).def hε,he] with h ha hh
  let A := primitive X (r+h) - primitive X r
  let R := A - h • X r
  have hy : ‖F (r+h) - F r - h • d‖ ≤ (|h| * c)^2 * ‖F r‖ + K * ‖R‖ := by
    refine norm_split (sq_nonneg _) hK ?_
    filter_upwards [Lp.coeFn_sub (F (r+h) - F r) (h • d),Lp.coeFn_sub (F (r+h)) (F r),
      Lp.coeFn_smul h d,Lp.coeFn_sub A (h • X r),Lp.coeFn_sub (primitive X (r+h)) (primitive X r),
      Lp.coeFn_smul h (X r),hF (r+h),hF r,hd,hk,increment hX hb r h] with ω e₁ e₂ e₃ e₄ e₅ e₆ a b d' k u
    dsimp only [R]
    rw [e₁,Pi.sub_apply,e₂,Pi.sub_apply,e₃,Pi.smul_apply,smul_eq_mul,e₄,Pi.sub_apply,e₅,Pi.sub_apply,
      e₆,Pi.smul_apply,smul_eq_mul,a,d',b]
    rw [b] at k
    exact quadratic u hh k
  have heq : (|h| * c)^2 * ‖F r‖ + K * ‖R‖ = c^2 * ‖F r‖ * h^2 + K * ‖R‖ := by
    rw [mul_pow,sq_abs]
    ring
  exact hy.trans (heq.trans_le ((le_abs_self _).trans ha))

theorem continuous_product (hX : Continuous X) (hF : Continuous F)
    (hc : 0 ≤ c) (hb : ∀ t, ∀ᵐ ω ∂μ, |X t ω| ≤ c)
    (hk : ∀ t, ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ ω ∂μ, |F t ω| ≤ K)
    (hd : ∀ t, ⇑(D t) =ᵐ[μ] fun ω => X t ω * F t ω) : Continuous D := by
  refine continuous_iff_continuousAt.mpr fun r => ?_
  obtain ⟨K,hK,hkr⟩ := hk r
  have h₁ := (((hF.tendsto r).sub (tendsto_const_nhds (x := F r))).norm).const_mul c
  have h₂ := (((hX.tendsto r).sub (tendsto_const_nhds (x := X r))).norm).const_mul K
  have ha := h₁.add h₂
  simp only [sub_self,norm_zero,mul_zero,add_zero] at ha
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ ha)
  intro t
  refine norm_split hc hK ?_
  filter_upwards [hb t,hkr,hd t,hd r,Lp.coeFn_sub (D t) (D r),Lp.coeFn_sub (F t) (F r),
    Lp.coeFn_sub (X t) (X r)] with ω hx hf he he' e₁ e₂ e₃
  rw [e₁,e₂,e₃,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,he,he']
  rw [show X t ω * F t ω - X r ω * F r ω =
    X t ω * (F t ω-F r ω) + F r ω * (X t ω-X r ω) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hf (abs_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Dyson
