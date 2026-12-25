module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.TableRadius
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Doubling, continuity and size of the logarithmic increase of the partition
function by a table of rotations,
research/critical-state/work/moderate.md, section 7.1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large.Plane
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] {u v : E → I} {J : E → ℝ}

theorem tableGain_double (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (x : I → ℝ) :
    4 * tableGain u v J t x ≤ tableGain u v J (fun e => 2 * t e) x := by
  have hc := tablePartition_double (charge u v) (edgeTable_nonneg (u := u) (v := v) hJ x)
    (Sum.elim t 0)
  have he : (fun k => 2 * (Sum.elim t 0 : E ⊕ I → ℝ) k) = Sum.elim (fun e => 2 * t e) 0 := by
    funext k
    cases k <;> simp
  rw [he] at hc
  have hp := XY.partition_pos (charge u v) (edgeTable u v J x) 1
  have h : tableRatio u v J t x ^ 4 ≤ tableRatio u v J (fun e => 2 * t e) x := by
    rw [tableRatio, tableRatio, div_pow, div_le_div_iff₀ (pow_pos hp 4) hp]
    refine (mul_le_mul_of_nonneg_right hc hp.le).trans_eq ?_
    ring
  have h1 := one_le_tableRatio (u := u) (v := v) hJ t x
  have h2 := Real.log_le_log (pow_pos (zero_lt_one.trans_le h1) 4) h
  rw [Real.log_pow] at h2
  exact_mod_cast h2

theorem tableGain_pow (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (x : I → ℝ) (j : ℕ) :
    4 ^ j * tableGain u v J t x ≤ tableGain u v J (fun e => 2 ^ j * t e) x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := tableGain_double (u := u) (v := v) hJ (fun e => 2 ^ j * t e) x
    have he : (fun e => 2 * (2 ^ j * t e)) = fun e => 2 ^ (j+1) * t e := by
      funext e
      ring
    rw [he] at h
    rw [pow_succ]
    linarith only [h, ih]

omit [Fintype I] [Fintype E] in
theorem continuous_edgeTable (k : E ⊕ I) : Continuous fun x : I → ℝ => edgeTable u v J x k := by
  cases k with
  | inl e => exact continuous_const.mul ((Real.continuous_sqrt.comp (continuous_apply _)).mul
      (Real.continuous_sqrt.comp (continuous_apply _)))
  | inr i => exact continuous_const

theorem continuous_tableRatio (t : E → ℝ) : Continuous (tableRatio u v J t) := by
  let G (s : E ⊕ I → ℝ) (x : I → ℝ) (y : I → Circle) :=
    tableWeight (charge u v) (edgeTable u v J x) s y
  have hG (s : E ⊕ I → ℝ) : Continuous (Function.uncurry (G s)) :=
    (continuous_finsetSum _ fun k _ => (Complex.continuous_ofReal.comp
      ((continuous_edgeTable k).comp continuous_fst)).mul
        ((continuous_shifted (charge u v k)).comp
          (continuous_const.prodMk continuous_snd))).cexp
  have h1 (s : E ⊕ I → ℝ) : Continuous (fun x => ∫ y, G s x y ∂XY.product I) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := XY.product I) (hG s) isCompact_univ
  have h2 : Continuous (fun x : I → ℝ => XY.partition (charge u v) (edgeTable u v J x) 1) := by
    have h := Complex.continuous_re.comp (h1 0)
    refine h.congr fun x => ?_
    exact (congrArg Complex.re (tablePartition_zero (charge u v) (edgeTable u v J x))).trans
      (Complex.ofReal_re _)
  exact (Complex.continuous_re.comp (h1 _)).div h2 fun _ => (XY.partition_pos _ _ _).ne'

theorem continuous_tableGain (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) :
    Continuous (tableGain u v J t) :=
  (continuous_tableRatio t).log fun x => (zero_lt_one.trans_le (one_le_tableRatio hJ t x)).ne'

/-- The increase is at most the second-order contact term. -/
theorem tableRatio_le (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) {x : I → ℝ} (hx : ∀ i, x i ≤ 1) :
    tableRatio u v J t x ≤ Real.exp (∑ e, J e * (Real.cosh (t e) - 1)) := by
  let A := edgeTable u v J x
  let s : E ⊕ I → ℝ := Sum.elim t 0
  have hA (k) : 0 ≤ A k := edgeTable_nonneg hJ x k
  have hre (k) (y : I → Circle) : XY.re (charge u v k y) ≤ 1 :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _))
  have hw (y : I → Circle) : ‖tableWeight (charge u v) A s y‖ ≤
      Real.exp (∑ e, J e * (Real.cosh (t e) - 1)) * XY.angleWeight (charge u v) A 1 y := by
    rw [tableWeight, Complex.norm_exp, XY.angleWeight, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : (∑ k, (A k : ℂ) * shifted (charge u v k) (s k) y).re =
        ∑ k, A k * (Real.cosh (s k) * XY.re (charge u v k y)) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.re_ofReal_mul]
      simp [shifted]
    have h2 : ∑ e, J e * (Real.cosh (t e) - 1) = ∑ k : E ⊕ I,
        Sum.elim (fun e => J e * (Real.cosh (t e) - 1)) (fun _ => 0) k := by
      rw [Fintype.sum_sum_type]
      simp
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [Pi.one_apply, mul_one]
    cases k with
    | inr i => simp [A, edgeTable]
    | inl e =>
      have ha : A (.inl e) ≤ J e := mul_le_of_le_one_right (hJ e)
        ((mul_le_mul (Real.sqrt_le_one.mpr (hx _)) (Real.sqrt_le_one.mpr (hx _))
          (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul 1))
      have hc : 0 ≤ Real.cosh (t e) - 1 := sub_nonneg.mpr (Real.one_le_cosh _)
      have h3 := mul_le_mul_of_nonneg_left (hre (.inl e) y) (mul_nonneg (hA (.inl e)) hc)
      have h4 := mul_le_mul_of_nonneg_right ha hc
      simp only [s, Sum.elim_inl]
      linarith only [h3, h4]
  have hp := XY.partition_pos (charge u v) A 1
  refine (div_le_iff₀ hp).mpr ?_
  refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  rw [XY.partition, ← integral_const_mul]
  exact integral_mono ((continuous_tableWeight _ _ _).norm.integrable_of_hasCompactSupport
    (.of_compactSpace _)) (((XY.continuous_angleWeight _ _ _).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _) hw

theorem sum_strength_le [DecidableEq I] (hJ : ∀ e, 0 ≤ J e) {D : ℝ}
    (hD : ∀ i, ∑ e, (if u e = i ∨ v e = i then J e else 0) ≤ D) :
    ∑ e, J e ≤ D * Fintype.card I := by
  have h : ∑ e, J e ≤ ∑ i, ∑ e, (if u e = i ∨ v e = i then J e else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun e _ => ?_
    have h1 := Finset.single_le_sum (f := fun i => if u e = i ∨ v e = i then J e else 0)
      (fun i _ => by split; exacts [hJ e, le_rfl]) (Finset.mem_univ (u e))
    simpa using h1
  refine h.trans ((Finset.sum_le_sum fun i _ => hD i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- For small rotations the increase is quadratic in their size. -/
theorem tableGain_le [DecidableEq I] (hJ : ∀ e, 0 ≤ J e) {D τ : ℝ}
    (hD : ∀ i, ∑ e, (if u e = i ∨ v e = i then J e else 0) ≤ D) (hτ : τ ≤ 1) {t : E → ℝ}
    (ht : ∀ e, |t e| ≤ τ) {x : I → ℝ} (hx : ∀ i, x i ≤ 1) :
    tableGain u v J t x ≤ D * τ^2 * Fintype.card I := by
  have h1 := Real.log_le_log (zero_lt_one.trans_le (one_le_tableRatio (u := u) (v := v) hJ t x))
    (tableRatio_le (u := u) (v := v) hJ t hx)
  rw [Real.log_exp] at h1
  refine h1.trans ?_
  have hc (e : E) : Real.cosh (t e) - 1 ≤ τ^2 := by
    have h2 : (t e)^2 ≤ τ^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (ht e) 2
    have h0 : 0 ≤ τ := (abs_nonneg _).trans (ht e)
    have h3 : (t e)^2 / 2 ≤ 1 := by nlinarith only [h2, hτ, h0]
    have h4 := Real.abs_exp_sub_one_le (x := (t e)^2 / 2)
      (by rwa [abs_of_nonneg (by positivity)])
    rw [abs_of_nonneg (by positivity : 0 ≤ (t e)^2 / 2)] at h4
    have h5 := Real.cosh_le_exp_half_sq (t e)
    linarith only [(le_abs_self _).trans h4, h5, h2]
  calc
    _ ≤ ∑ e, J e * τ^2 := Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hc e) (hJ e)
    _ = (∑ e, J e) * τ^2 := by rw [Finset.sum_mul]
    _ ≤ (D * Fintype.card I) * τ^2 :=
      mul_le_mul_of_nonneg_right (sum_strength_le hJ hD) (sq_nonneg _)
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange
end
