module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dual.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Prepared
public import UniqueCFT.Entropy.Pressure.Approximation.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Relative entropy is continuous in a unit vector with a common
exterior preparation rate. The score of a trial splits its linear
term between the prepared vector and the norm error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dual

open Filter MeasureTheory Real Set
open UniqueCFT.Entropy.Kosaki (integrand envelope integrableOn_envelope integrand_le_envelope)
open scoped Topology

variable {A t : ℝ}

open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Pressure.Approximation
open scoped InnerProductSpace
local notation "V" => UniqueCFT.Entropy.Pressure.Approximation.value

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {x Ω : H}

private theorem trial (hx : ‖x‖ = 1) (ht : 0 < t) {Y : H →L[ℂ] H} (hy : Y ∈ M.commutant) :
    V M Ω x t ≤ ‖Y‖^2 + ‖x-Y Ω‖^2*t⁻¹ := by
  rw [value_eq]
  refine ciSup_le fun X => ?_
  have h₁ : (⟪Y Ω,X.val x⟫_ℂ).re ≤ ‖Y‖ * ‖star X.val Ω‖ := by
    have he := VonNeumannAlgebra.mem_commutant_iff.mp hy _ (star_mem X.property)
    have h : ⟪Y Ω,X.val x⟫_ℂ = ⟪Y (star X.val Ω),x⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint]
      exact congrArg (fun z => ⟪z,x⟫_ℂ) (DFunLike.congr_fun he Ω)
    rw [h]
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [hx,mul_one]
    exact Y.le_opNorm _
  have h₂ := (Complex.re_le_norm ⟪x-Y Ω,X.val x⟫_ℂ).trans (norm_inner_le_norm _ _)
  rw [inner_sub_left,Complex.sub_re] at h₂
  have h₃ : 2 * (‖x-Y Ω‖ * ‖X.val x‖) ≤ t * ‖X.val x‖^2 + ‖x-Y Ω‖^2*t⁻¹ := by
    field_simp
    linarith only [sq_nonneg (‖x-Y Ω‖ - t * ‖X.val x‖)]
  rw [direct,sample]
  linarith only [h₁,h₂,h₃,sq_nonneg (‖Y‖ - ‖star X.val Ω‖)]

private theorem error (A : ℝ) (n : ℕ) :
    A * (1+log (64^n)) / 64^n ≤ |A| *(1+log 64)*(1/32)^n := by
  have hl : 0 < Real.log 64 := Real.log_pos (by norm_num)
  rw [log_pow,div_le_iff₀ (by positivity : 0 < (64:ℝ)^n),
    mul_assoc _ ((1/32)^n),← mul_pow,show (1:ℝ)/32*64 = 2 by norm_num,mul_assoc |A|]
  have h₁ : 1 ≤ (2:ℝ)^n := one_le_pow₀ one_le_two
  have hn : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (show n < 2^n from Nat.lt_two_pow_self).le
  refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
  linarith only [h₁,mul_le_mul_of_nonneg_right hn hl.le]

theorem prepared_bound (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (h : Prepares M Ω x A) (ht : 0 < t) :
    ‖integrand (V M Ω x) t‖ ≤ majorant (|A| *(1+log 64)) t := by
  rw [Real.norm_of_nonneg (integrand_nonneg M hΩ hx ht),integrand]
  refine le_min (sub_le_sub_right (value_upper M Ω hx ht) _) (le_ciInf fun n => ?_)
  obtain ⟨Y,hY,hn,he⟩ := h (64^n) (one_le_pow₀ (by decide))
  rw [Nat.cast_pow,Nat.cast_ofNat] at hn he
  refine (sub_le_self _ (by positivity)).trans ((trial (Ω := Ω) hx ht hY).trans
    (add_le_add ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (he.trans (error A n)) 2) (by positivity))))
  rw [two_mul,exp_add,← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hn 2

theorem prepared_finite (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (h : Prepares M Ω x A) :
    IntegrableOn (integrand (score M (expect x) (expect Ω))) (Ioi 0) := by
  refine (integrable_majorant (|A| *(1+log 64))).mono'
    ((integrand_continuousOn M Ω x).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using prepared_bound hΩ hx h ht

theorem prepared_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {f : ι → H}
    (hΩ : ‖Ω‖ = 1) (_hx : ‖x‖ = 1) (hf : Tendsto f l (𝓝 x))
    (h : ∀ᶠ i in l, ‖f i‖ = 1 ∧ Prepares M Ω (f i) A) :
    Tendsto (fun i => relative M (expect (f i)) (expect Ω)) l
      (𝓝 (relative M (expect x) (expect Ω))) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun i => integrand (V M Ω (f i))) (f := integrand (V M Ω x))
    (majorant (|A| *(1+log 64)))
    (.of_forall fun i => (integrand_continuousOn M Ω (f i)).aestronglyMeasurable measurableSet_Ioi)
    ?_ (integrable_majorant _) ?_
  · filter_upwards [h] with i hi
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using prepared_bound hΩ hi.1 hi.2 ht
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (value_tendsto M Ω hf tendsto_const_nhds ht).sub_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dual
