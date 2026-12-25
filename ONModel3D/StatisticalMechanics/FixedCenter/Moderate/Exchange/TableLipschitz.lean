module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.TableRadius
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Sphere
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The logarithmic partition function of the angles is Lipschitz in the squared
radii. Turning one angle by π averages the weight to a hyperbolic cosine, which
depends smoothly on the squared radius,
research/critical-state/work/moderate.md, section 7.1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large.Plane
open scoped ComplexConjugate

theorem cosh_growth {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Real.cosh t ≤ Real.exp ((t^2 - s^2) / 2) * Real.cosh s := by
  let f (x : ℝ) := Real.exp (-(x^2 / 2)) * Real.cosh x
  have hd (x : ℝ) : HasDerivAt f (Real.exp (-(x^2 / 2)) * (Real.sinh x - x * Real.cosh x)) x := by
    have h1 : HasDerivAt (fun x : ℝ => -(x^2 / 2)) (-x) x :=
      (((hasDerivAt_pow 2 x).div_const 2).neg).congr_deriv (by simp)
    exact (h1.exp.mul (Real.hasDerivAt_cosh x)).congr_deriv (by ring)
  have ha : AntitoneOn f (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [(hd x).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (Large.Sign.sinh_le x hx.le))
  have h := ha (Set.mem_Ici.mpr hs) (Set.mem_Ici.mpr (hs.trans hst)) hst
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (t^2 / 2)).le
  simp only [f, ← mul_assoc, ← Real.exp_add] at h'
  rw [add_neg_cancel, Real.exp_zero, one_mul] at h'
  refine h'.trans_eq ?_
  congr 2
  ring

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {u v : E → I} {J : E → ℝ}

/-- The radius of one site enters the partition function through a hyperbolic cosine. -/
theorem partition_update (huv : ∀ e, u e ≠ v e) (hJ : ∀ e, 0 ≤ J e) {D R : ℝ}
    (hD : ∀ i, ∑ e, (if u e = i ∨ v e = i then J e else 0) ≤ D) {x : I → ℝ}
    (hx : ∀ i, x i ≤ R) (i : I) :
    ∃ H g : C(I → Circle,ℝ), (∀ y, |g y| ≤ D * √R) ∧ ∀ s : ℝ,
      XY.partition (charge u v) (edgeTable u v J (Function.update x i s)) 1 =
        ∫ y, Real.exp (H y) * Real.cosh (√s * g y) ∂XY.product I := by
  classical
  let T : Finset E := Finset.univ.filter fun e => u e = i ∨ v e = i
  let o (e : E) : I := if u e = i then v e else u e
  let c (e : E) (y : I → Circle) : ℝ := XY.re (y (u e) / y (v e))
  have hc (e : E) : Continuous (c e) := XY.continuous_re.comp
    ((continuous_apply (u e)).div' (continuous_apply (v e)))
  have hc1 (e : E) (y) : |c e y| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)
  let H : C(I → Circle,ℝ) := ⟨fun y => ∑ e ∈ Finset.univ.filter (fun e => ¬(u e = i ∨ v e = i)),
    J e * (√(x (u e)) * √(x (v e))) * c e y,
      continuous_finsetSum _ fun e _ => continuous_const.mul (hc e)⟩
  let g : C(I → Circle,ℝ) := ⟨fun y => ∑ e ∈ T, J e * √(x (o e)) * c e y,
    continuous_finsetSum _ fun e _ => continuous_const.mul (hc e)⟩
  refine ⟨H,g,fun y => ?_,fun s => ?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∑ e ∈ T, |J e * √(x (o e)) * c e y| ≤ ∑ e ∈ T, J e * √R := by
      refine Finset.sum_le_sum fun e _ => ?_
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hJ e) (Real.sqrt_nonneg _))]
      exact (mul_le_of_le_one_right (mul_nonneg (hJ e) (Real.sqrt_nonneg _)) (hc1 e y)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hx _)) (hJ e))
    refine h1.trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [Finset.sum_filter]
    exact hD i
  · have hw (y : I → Circle) : XY.angleWeight (charge u v)
        (edgeTable u v J (Function.update x i s)) 1 y = Real.exp (H y + √s * g y) := by
      rw [XY.angleWeight, Fintype.sum_sum_type]
      refine congrArg Real.exp ?_
      simp only [edgeTable, Sum.elim_inl, Sum.elim_inr, charge_edge, Pi.one_apply, mul_one,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e => u e = i ∨ v e = i),
        add_comm]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e he => ?_) ?_
      · have he := (Finset.mem_filter.mp he).2
        rw [not_or] at he
        rw [Function.update_of_ne he.1, Function.update_of_ne he.2]
      · change _ = √s * ∑ e ∈ T, J e * √(x (o e)) * c e y
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        have he := (Finset.mem_filter.mp he).2
        change J e * _ * c e y = _
        by_cases hu : u e = i
        · have hv : v e ≠ i := fun h => huv e (hu.trans h.symm)
          simp only [o, hu, ite_true, Function.update_self, Function.update_of_ne hv]
          ring
        · have hv : v e = i := he.resolve_left hu
          simp only [o, hv, hu, ite_false, Function.update_self, Function.update_of_ne hu]
          ring
    let k : I → Circle := Function.update 1 i (Circle.exp Real.pi)
    have hpi : (Circle.exp Real.pi : ℂ) = -1 := by
      rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    have hk (e : E) (y : I → Circle) : c e (k*y) = if e ∈ T then -c e y else c e y := by
      have h0 : ((k*y) (u e) / (k*y) (v e) : Circle) = (k (u e) / k (v e)) * (y (u e) / y (v e)) := by
        simp only [Pi.mul_apply]
        exact mul_div_mul_comm _ _ _ _
      have h1 : (k (u e) / k (v e) : Circle) = if e ∈ T then Circle.exp Real.pi else 1 := by
        by_cases hu : u e = i
        · have hv : v e ≠ i := fun h => huv e (hu.trans h.symm)
          simp [T, k, hu, Function.update_of_ne hv]
        · by_cases hv : v e = i
          · have hinv : (Circle.exp Real.pi)⁻¹ = Circle.exp Real.pi := by
              apply Circle.ext
              rw [Circle.coe_inv, hpi]
              norm_num
            simp [T, k, hv, Function.update_of_ne hu, hinv]
          · simp [T, k, hu, hv]
      simp only [c]
      rw [h0, h1]
      split
      · simp [XY.re, hpi]
      · rw [one_mul]
    have hkH (y) : H (k*y) = H y := Finset.sum_congr rfl fun e he => by
      rw [hk, ite_eq_right]
      exact fun h => (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp h).2
    have hkg (y) : g (k*y) = -g y := by
      change (∑ e ∈ T, _) = -∑ e ∈ T, _
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [hk, ite_eq_left he, mul_neg]
    have hi (r : ℝ) : Integrable (fun y => Real.exp (H y + r * g y)) (XY.product I) :=
      ((H.continuous.add (continuous_const.mul g.continuous)).rexp).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have h2 : (∫ y, Real.exp (H y + √s * g y) ∂XY.product I) =
        ∫ y, Real.exp (H y + -√s * g y) ∂XY.product I := by
      rw [← integral_mul_left_eq_self (fun y => Real.exp (H y + √s * g y)) k]
      simp only [hkH, hkg, mul_neg, neg_mul]
    rw [XY.partition]
    simp only [hw]
    have h3 : (∫ y, Real.exp (H y) * Real.cosh (√s * g y) ∂XY.product I) =
        ((∫ y, Real.exp (H y + √s * g y) ∂XY.product I) +
          ∫ y, Real.exp (H y + -√s * g y) ∂XY.product I) / 2 := by
      rw [← integral_add (hi _) (hi _), ← integral_div]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [Real.cosh_eq, Real.exp_add, neg_mul]
      ring
    rw [h3, ← h2]
    ring

theorem tableLog_update (huv : ∀ e, u e ≠ v e) (hJ : ∀ e, 0 ≤ J e) {D R : ℝ} (hR : 0 ≤ R)
    (hD : ∀ i, ∑ e, (if u e = i ∨ v e = i then J e else 0) ≤ D) {x : I → ℝ}
    (hx : ∀ i, x i ≤ R) (i : I) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    tableLog u v J (Function.update x i s) ≤ tableLog u v J (Function.update x i t) ∧
      tableLog u v J (Function.update x i t) ≤
        tableLog u v J (Function.update x i s) + D^2 * R / 2 * (t-s) := by
  obtain ⟨H,g,hg,hZ⟩ := partition_update huv hJ hD hx i
  have hi (r : ℝ) : Integrable (fun y => Real.exp (H y) * Real.cosh (√r * g y)) (XY.product I) :=
    (H.continuous.rexp.mul (Real.continuous_cosh.comp
      (continuous_const.mul g.continuous))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp (r : ℝ) := XY.partition_pos (charge u v) (edgeTable u v J (Function.update x i r)) 1
  constructor
  · refine Real.log_le_log (hp s) ?_
    rw [hZ, hZ]
    refine integral_mono (hi s) (hi t) fun y => mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hst) (abs_nonneg _)
  · have h : XY.partition (charge u v) (edgeTable u v J (Function.update x i t)) 1 ≤
        Real.exp (D^2 * R / 2 * (t-s)) *
          XY.partition (charge u v) (edgeTable u v J (Function.update x i s)) 1 := by
      rw [hZ, hZ, ← integral_const_mul]
      refine integral_mono (hi t) ((hi s).const_mul _) fun y => ?_
      have hc := cosh_growth (mul_nonneg (Real.sqrt_nonneg s) (abs_nonneg (g y)))
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hst) (abs_nonneg (g y)))
      have hr (r : ℝ) : Real.cosh (√r * |g y|) = Real.cosh (√r * g y) := by
        rw [← Real.cosh_abs (√r * g y), abs_mul, abs_of_nonneg (Real.sqrt_nonneg r)]
      rw [hr, hr, mul_pow, mul_pow, Real.sq_sqrt hs, Real.sq_sqrt (hs.trans hst), sq_abs] at hc
      have hb : (t * g y^2 - s * g y^2) / 2 ≤ D^2 * R / 2 * (t-s) := by
        have h1 : g y^2 ≤ D^2 * R := by
          have h2 := pow_le_pow_left₀ (abs_nonneg _) (hg y) 2
          rwa [sq_abs, mul_pow, Real.sq_sqrt hR] at h2
        have h3 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hst)
        linarith only [h3]
      have hc' := hc.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb)
        (Real.cosh_pos _).le)
      refine (mul_le_mul_of_nonneg_left hc' (Real.exp_pos (H y)).le).trans_eq ?_
      ring
    refine (Real.log_le_log (hp t) h).trans_eq ?_
    rw [Real.log_mul (Real.exp_pos _).ne' (hp s).ne', Real.log_exp, tableLog, add_comm]

/-- The logarithmic partition function is Lipschitz in the squared radii on a bounded box. -/
theorem tableLog_lipschitz (huv : ∀ e, u e ≠ v e) (hJ : ∀ e, 0 ≤ J e) {D R : ℝ} (hR : 0 ≤ R)
    (hD : ∀ i, ∑ e, (if u e = i ∨ v e = i then J e else 0) ≤ D) {x y : I → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ R) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ R) :
    |tableLog u v J y - tableLog u v J x| ≤ D^2 * R / 2 * ∑ i, |y i - x i| := by
  have key (S : Finset I) : |tableLog u v J (S.piecewise y x) - tableLog u v J x| ≤
      D^2 * R / 2 * ∑ i ∈ S, |y i - x i| := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      let z := S.piecewise y x
      have hz (k : I) : z k ≤ R := by
        by_cases hk : k ∈ S
        · simp only [z, Finset.piecewise_eq_of_mem _ _ _ hk]
          exact (hy k).2
        · simp only [z, Finset.piecewise_eq_of_notMem _ _ _ hk]
          exact (hx k).2
      have h1 : z = Function.update z i (x i) := by
        have h : z i = x i := Finset.piecewise_eq_of_notMem _ _ _ hi
        rw [← h, Function.update_eq_self]
      have h2 : |tableLog u v J (Function.update z i (y i)) -
          tableLog u v J (Function.update z i (x i))| ≤ D^2 * R / 2 * |y i - x i| := by
        rcases le_total (x i) (y i) with h | h
        · obtain ⟨a,b⟩ := tableLog_update huv hJ hR hD hz i (hx i).1 h
          rw [abs_of_nonneg (sub_nonneg.mpr a), abs_of_nonneg (sub_nonneg.mpr h)]
          linarith only [b]
        · obtain ⟨a,b⟩ := tableLog_update huv hJ hR hD hz i (hy i).1 h
          rw [abs_of_nonpos (sub_nonpos.mpr a), abs_of_nonpos (sub_nonpos.mpr h)]
          linarith only [b]
      rw [← h1] at h2
      rw [Finset.piecewise_insert, Finset.sum_insert hi, mul_add]
      have h3 := abs_add_le (tableLog u v J (Function.update z i (y i)) - tableLog u v J z)
        (tableLog u v J z - tableLog u v J x)
      rw [sub_add_sub_cancel] at h3
      exact h3.trans (add_le_add h2 ih)
  have h := key Finset.univ
  rwa [Finset.piecewise_univ] at h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange
end
