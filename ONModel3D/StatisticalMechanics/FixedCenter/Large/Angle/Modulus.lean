module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Tower
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Expansion
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! The modulus of the conditional average of one twisted block,
uniform-phase-diagram/center/angle.md, lines 60–66. The contact term enters
with its average and the current with its conditional variance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle

open MeasureTheory PhaseDiagram LeeYang
open QuantumFieldTheory.SpinField.Critical.Charge

theorem abs_cosh_sub_le {x : ℝ} (hx : |x| ≤ 1) : |Real.cosh x - 1 - x^2 / 2| ≤ x^4 := by
  have h1 := Real.exp_bound hx (n := 4) (by norm_num)
  have h2 := Real.exp_bound (x := -x) (by rwa [abs_neg]) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2
  have h4 : |x|^4 = x^4 := by rw [← abs_pow]; exact abs_of_nonneg (by positivity)
  rw [h4] at h1 h2
  rw [abs_le] at h1 h2 ⊢
  rw [Real.cosh_eq]
  have h0 : 0 ≤ x^4 := by positivity
  constructor <;> nlinarith

theorem abs_sinh_sub_le {x : ℝ} (hx : |x| ≤ 1) : |Real.sinh x - x| ≤ |x|^3 := by
  have h1 := Real.exp_bound hx (n := 3) (by norm_num)
  have h2 := Real.exp_bound (x := -x) (by rwa [abs_neg]) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2
  have h0 : 0 ≤ |x|^3 := by positivity
  rw [abs_le] at h1 h2 ⊢
  rw [Real.sinh_eq]
  constructor <;> nlinarith

variable {N : ℕ+} {i j : Fin N}

theorem norm_planar_le (h : i ≠ j) (s : Spin N) : ‖planar i j s.val‖ ≤ 1 := by
  have hs := planar_norm_sq h s.val
  rw [norm_eq_of_mem_sphere, one_pow] at hs
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖transverse i j s.val‖])

theorem abs_contact_le (h : i ≠ j) (s t : Spin N) : |contact i j s t| ≤ 1 := by
  rw [contact_eq]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj]
  exact (mul_le_mul (norm_planar_le h s) (norm_planar_le h t) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

theorem abs_wedge_le (h : i ≠ j) (s t : Spin N) : |wedge i j s t| ≤ 1 := by
  rw [wedge_eq]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj]
  exact (mul_le_mul (norm_planar_le h s) (norm_planar_le h t) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

theorem continuous_contact (i j : Fin N) :
    Continuous fun p : Spin N × Spin N => contact i j p.1 p.2 := by
  unfold contact
  fun_prop

theorem continuous_wedge (i j : Fin N) :
    Continuous fun p : Spin N × Spin N => wedge i j p.1 p.2 := by
  unfold wedge
  fun_prop

variable {I E L : Type} [Fintype E] {u v : E → I} {J a : E → ℝ}

theorem continuous_edges {Q : Spin N × Spin N → ℝ} (hQ : Continuous Q) (c : E → ℝ) :
    Continuous fun σ : I → Spin N => ∑ e, c e * Q (σ (u e), σ (v e)) :=
  continuous_finsetSum _ fun e _ => continuous_const.mul
    (hQ.comp ((continuous_apply (u e)).prodMk (continuous_apply (v e))))

theorem continuous_flow (u v : E → I) (J a : E → ℝ) : Continuous (flow u v J i j a) :=
  continuous_edges (continuous_wedge i j) fun e => J e * a e

theorem continuous_cost (u v : E → I) (J a : E → ℝ) : Continuous (cost u v J i j a) :=
  continuous_edges (continuous_contact i j) fun e => J e * (a e)^2

theorem continuous_twist (u v : E → I) (J a : E → ℝ) : Continuous (twist u v J i j a) :=
  (Complex.continuous_ofReal.comp (continuous_edges (continuous_contact i j)
    fun e => J e * (Real.cosh (a e) - 1))).add (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_edges (continuous_wedge i j)
        fun e => J e * Real.sinh (a e))))

/-- A weighted sum of bounded edge readings. -/
theorem abs_edges_le {q : E → ℝ} (hq : ∀ e, |q e| ≤ 1) (hJ : ∀ e, 0 ≤ J e) {c : E → ℝ} {B r : ℝ}
    (hB : ∑ e, J e ≤ B) (hr : 0 ≤ r) (hc : ∀ e, |c e| ≤ r) : |∑ e, J e * c e * q e| ≤ B * r := by
  calc |∑ e, J e * c e * q e| ≤ ∑ e, |J e * c e * q e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e, J e * r := Finset.sum_le_sum fun e _ => by
        rw [abs_mul, abs_mul, abs_of_nonneg (hJ e), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (hJ e)
        exact (mul_le_mul (hc e) (hq e) (abs_nonneg _) hr).trans_eq (mul_one r)
    _ = (∑ e, J e) * r := (Finset.sum_mul _ _ _).symm
    _ ≤ B * r := mul_le_mul_of_nonneg_right hB hr

variable [Fintype L] (h : i ≠ j) (ι : L → I) {H : (I → Spin N) → ℝ}

/-- The conditional variance in a block. -/
def variance (H A : (I → Spin N) → ℝ) (σ : I → Spin N) : ℝ :=
  cond h ι H (fun σ => (A σ)^2) σ - (cond h ι H A σ)^2

theorem variance_nonneg {A : (I → Spin N) → ℝ} (hH : Continuous H) (hA : Continuous A)
    (σ : I → Spin N) : 0 ≤ variance h ι H A σ := sub_nonneg.mpr (sq_cond_le h ι hH hA σ)

theorem variance_steady (H A : (I → Spin N) → ℝ) : Steady h ι (variance h ι H A) := fun y σ => by
  rw [variance, cond_steady h ι H _ y σ, cond_steady h ι H _ y σ, variance]

theorem continuous_variance {A : (I → Spin N) → ℝ} (hH : Continuous H) (hA : Continuous A) :
    Continuous (variance h ι H A) :=
  (continuous_cond h ι hH (hA.pow 2)).sub ((continuous_cond h ι hH hA).pow 2)

/-- The real part of the second cumulant of the twist. -/
private theorem cumulant_bound {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsProbabilityMeasure m] {R S f c : X → ℝ} (iR : Integrable R m) (iS : Integrable S m)
    (iR2 : Integrable (fun x => R x ^ 2) m) (iS2 : Integrable (fun x => S x ^ 2) m)
    (iRS : Integrable (fun x => R x * S x) m)
    (if1 : Integrable f m) (if2 : Integrable (fun x => f x ^ 2) m) (ic : Integrable c m)
    {t B : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) (hB : 1 ≤ B)
    (hR : ∀ x, |R x - t^2 / 2 * c x| ≤ B * t^4) (hR0 : ∀ x, |R x| ≤ B * t^2)
    (hS : ∀ x, |S x - t * f x| ≤ B * t^3) (hf : ∀ x, |f x| ≤ B) :
    ((∫ x, ((R x : ℂ) + Complex.I * S x) ∂m) +
      ((∫ x, ((R x : ℂ) + Complex.I * S x)^2 ∂m) -
        (∫ x, ((R x : ℂ) + Complex.I * S x) ∂m)^2) / 2).re ≤
      t^2 / 2 * ((∫ x, c x ∂m) - ((∫ x, f x ^ 2 ∂m) - (∫ x, f x ∂m)^2)) + 20 * (t * B)^3 := by
  have cR : Integrable (fun x => (R x : ℂ)) m := iR.ofReal
  have cS : Integrable (fun x => Complex.I * (S x : ℂ)) m := iS.ofReal.const_mul _
  have e1 : (∫ x, ((R x : ℂ) + Complex.I * S x) ∂m) = (∫ x, R x ∂m : ℝ) + Complex.I * (∫ x, S x ∂m : ℝ) := by
    rw [integral_add cR cS, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]
  have e2 : (∫ x, ((R x : ℂ) + Complex.I * S x)^2 ∂m) =
      ((∫ x, R x ^ 2 ∂m) - (∫ x, S x ^ 2 ∂m) : ℝ) + Complex.I * (2 * ∫ x, R x * S x ∂m : ℝ) := by
    have hp (x) : ((R x : ℂ) + Complex.I * S x)^2 =
        ((R x ^ 2 - S x ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * (R x * S x) : ℝ) : ℂ) := by
      push_cast
      linear_combination (S x : ℂ)^2 * Complex.I_sq
    simp only [hp]
    have i1 : Integrable (fun x => ((R x ^ 2 - S x ^ 2 : ℝ) : ℂ)) m := (iR2.sub iS2).ofReal
    have i2 : Integrable (fun x => Complex.I * ((2 * (R x * S x) : ℝ) : ℂ)) m :=
      (iRS.const_mul 2).ofReal.const_mul _
    rw [integral_add i1 i2, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
      integral_sub iR2 iS2, integral_const_mul]
  rw [e1, e2]
  set r := ∫ x, R x ∂m
  set s := ∫ x, S x ∂m
  have hre : (((r:ℝ) : ℂ) + Complex.I * ((s:ℝ):ℂ) + ((((∫ x, R x ^ 2 ∂m) - (∫ x, S x ^ 2 ∂m) : ℝ) : ℂ) +
      Complex.I * ((2 * ∫ x, R x * S x ∂m : ℝ) : ℂ) - (((r:ℝ) : ℂ) + Complex.I * ((s:ℝ):ℂ))^2) / 2).re =
      r + ((∫ x, R x ^ 2 ∂m) - (∫ x, S x ^ 2 ∂m) - (r^2 - s^2)) / 2 := by
    simp [sq]
  rw [hre]
  have hc {g : X → ℝ} {C : ℝ} (hg : ∀ x, |g x| ≤ C) : |∫ x, g x ∂m| ≤ C := by
    simpa using norm_integral_le_of_norm_le_const (μ := m) (f := g) (C := C)
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hg x))
  have b0 : 0 ≤ t * B := mul_nonneg ht (zero_le_one.trans hB)
  have hBB : B ≤ B^2 := by nlinarith
  have ht4 : t^4 ≤ t^3 := by nlinarith [pow_nonneg ht 3]
  have hB3 : B^2 ≤ B^3 := by nlinarith [sq_nonneg B]
  have k1 : B^2 * t^4 ≤ (t*B)^3 := by
    calc B^2 * t^4 ≤ B^3 * t^3 := mul_le_mul hB3 ht4 (by positivity) (by positivity)
      _ = (t*B)^3 := by ring
  have k2 : B * t^4 ≤ (t*B)^3 := (mul_le_mul_of_nonneg_right hBB (by positivity)).trans k1
  have r1 : r ≤ t^2 / 2 * (∫ x, c x ∂m) + (t*B)^3 := by
    have h := hc hR
    rw [integral_sub iR (ic.const_mul _), integral_const_mul] at h
    linarith [(abs_le.mp h).2]
  have r2 : (∫ x, R x ^ 2 ∂m) ≤ (t*B)^3 := by
    have h := hc (g := fun x => R x ^ 2) (C := B^2 * t^4) fun x => by
      rw [abs_pow]
      calc |R x|^2 ≤ (B * t^2)^2 := pow_le_pow_left₀ (abs_nonneg _) (hR0 x) 2
        _ = B^2 * t^4 := by ring
    exact ((abs_le.mp h).2).trans k1
  have r3 : t^2 * (∫ x, f x ^ 2 ∂m) - 4 * (t*B)^3 ≤ ∫ x, S x ^ 2 ∂m := by
    have h := hc (g := fun x => S x ^ 2 - t^2 * f x ^ 2) (C := 4 * (B^2 * t^4)) fun x => by
      have hd : S x ^ 2 - t^2 * f x ^ 2 = (S x - t * f x) * (S x - t * f x + 2 * (t * f x)) := by
        ring
      have ht3 : B * t^3 ≤ B * t := by
        refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hB)
        nlinarith [sq_nonneg t, mul_nonneg ht (sq_nonneg t)]
      have hq : |S x - t * f x + 2 * (t * f x)| ≤ 3 * (B * t) := by
        refine (abs_add_le _ _).trans ?_
        have : |2 * (t * f x)| ≤ 2 * (B * t) := by
          rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_pos (by norm_num : (0:ℝ) < 2)]
          nlinarith [mul_le_mul_of_nonneg_left (hf x) ht]
        linarith [hS x]
      rw [hd, abs_mul]
      calc |S x - t * f x| * |S x - t * f x + 2 * (t * f x)| ≤ (B * t^3) * (3 * (B * t)) :=
            mul_le_mul (hS x) hq (abs_nonneg _) (by positivity)
        _ ≤ 4 * (B^2 * t^4) := by nlinarith [mul_nonneg (sq_nonneg B) (pow_nonneg ht 4)]
    rw [integral_sub iS2 (if2.const_mul _), integral_const_mul] at h
    linarith [(abs_le.mp h).1]
  have r4 : s^2 ≤ t^2 * (∫ x, f x ∂m)^2 + 4 * (t*B)^3 := by
    have h := hc hS
    rw [integral_sub iS (if1.const_mul _), integral_const_mul] at h
    have hg := hc hf
    set g := ∫ x, f x ∂m
    have ht3 : B * t^3 ≤ B * t := by
      refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hB)
      nlinarith [sq_nonneg t, mul_nonneg ht (sq_nonneg t)]
    have hd : s^2 - t^2 * g^2 = (s - t * g) * (s - t * g + 2 * (t * g)) := by ring
    have hq : |s - t * g + 2 * (t * g)| ≤ 3 * (B * t) := by
      refine (abs_add_le _ _).trans ?_
      have : |2 * (t * g)| ≤ 2 * (B * t) := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        nlinarith [mul_le_mul_of_nonneg_left hg ht]
      linarith
    have hm : |s^2 - t^2 * g^2| ≤ 4 * (B^2 * t^4) := by
      rw [hd, abs_mul]
      calc |s - t * g| * |s - t * g + 2 * (t * g)| ≤ (B * t^3) * (3 * (B * t)) :=
            mul_le_mul h hq (abs_nonneg _) (by positivity)
        _ ≤ 4 * (B^2 * t^4) := by nlinarith [mul_nonneg (sq_nonneg B) (pow_nonneg ht 4)]
    linarith [(abs_le.mp hm).2]
  have k0 : 0 ≤ (t*B)^3 := pow_nonneg b0 3
  nlinarith [sq_nonneg r]

/-- The average of one twisted block. -/
theorem norm_cond_twist_le (hH : Continuous H) (hJ : ∀ e, 0 ≤ J e) {B t : ℝ}
    (hs : ∑ e, J e ≤ B) (hB : 1 ≤ B) (ht : 0 ≤ t) (hb : 12 * (t * B) ≤ 1)
    (ha : ∀ e, |a e| ≤ 1) (σ : I → Spin N) :
    ‖cond h ι H (fun σ => Complex.exp (twist u v J i j (fun e => t * a e) σ)) σ‖ ≤
      Real.exp (t^2 / 2 * (cond h ι H (cost u v J i j a) σ -
        variance h ι H (flow u v J i j a) σ) + 1100 * (t * B)^3) := by
  have hm := orbitLaw_probability h ι hH σ
  have h1 : t ≤ 1 := by nlinarith
  have hx (e : E) : |t * a e| ≤ t := by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_of_le_one_right ht (ha e)
  have hx1 (e : E) : |t * a e| ≤ 1 := (hx e).trans h1
  let R (σ : I → Spin N) := ∑ e, J e * (Real.cosh (t * a e) - 1) * contact i j (σ (u e)) (σ (v e))
  let S (σ : I → Spin N) := ∑ e, J e * Real.sinh (t * a e) * wedge i j (σ (u e)) (σ (v e))
  have cR : Continuous R := continuous_edges (continuous_contact i j) _
  have cS : Continuous S := continuous_edges (continuous_wedge i j) _
  have hT (σ : I → Spin N) : twist u v J i j (fun e => t * a e) σ = (R σ : ℂ) + Complex.I * S σ := rfl
  have p4 (e : E) : (t * a e)^4 ≤ t^4 := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ (t * a e)^4), abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx e) 4
  have p2 (e : E) : (t * a e)^2 ≤ t^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx e) 2
  have p3 (e : E) : |t * a e|^3 ≤ t^3 := pow_le_pow_left₀ (abs_nonneg _) (hx e) 3
  have bR (σ) : |R σ - t^2 / 2 * cost u v J i j a σ| ≤ B * t^4 := by
    have he : R σ - t^2 / 2 * cost u v J i j a σ =
        ∑ e, J e * (Real.cosh (t * a e) - 1 - (t * a e)^2 / 2) * contact i j (σ (u e)) (σ (v e)) := by
      simp only [R, cost, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [he]
    exact abs_edges_le (fun e => abs_contact_le h _ _) hJ hs (by positivity) fun e =>
      (abs_cosh_sub_le (hx1 e)).trans (p4 e)
  have bc (e : E) : |Real.cosh (t * a e) - 1| ≤ t^2 := by
    have h3 := abs_cosh_sub_le (hx1 e)
    have h5 : (t * a e)^4 ≤ (t * a e)^2 / 2 ∨ True := Or.inr trivial
    have h6 : (t * a e)^2 ≤ 1 / 144 := by
      have : t ≤ 1 / 12 := by nlinarith
      calc (t * a e)^2 ≤ t^2 := p2 e
        _ ≤ 1 / 144 := by nlinarith
    have h7 := abs_le.mp h3
    rw [abs_le]
    constructor <;> nlinarith [p2 e, sq_nonneg (t * a e), sq_nonneg t]
  have bR0 (σ) : |R σ| ≤ B * t^2 :=
    abs_edges_le (fun e => abs_contact_le h _ _) hJ hs (by positivity) bc
  have bS (σ) : |S σ - t * flow u v J i j a σ| ≤ B * t^3 := by
    have he : S σ - t * flow u v J i j a σ =
        ∑ e, J e * (Real.sinh (t * a e) - t * a e) * wedge i j (σ (u e)) (σ (v e)) := by
      simp only [S, flow, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [he]
    exact abs_edges_le (fun e => abs_wedge_le h _ _) hJ hs (by positivity) fun e =>
      (abs_sinh_sub_le (hx1 e)).trans (p3 e)
  have bf (σ) : |flow u v J i j a σ| ≤ B := by
    have := abs_edges_le (r := 1) (fun e => abs_wedge_le h (σ (u e)) (σ (v e))) hJ hs zero_le_one ha
    rwa [mul_one] at this
  have B0 : 0 ≤ B := zero_le_one.trans hB
  have bw (σ) : ‖twist u v J i j (fun e => t * a e) σ‖ ≤ 3 * (t * B) := by
    rw [hT]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have hS2 : |S σ| ≤ 2 * (t * B) := by
      have h3 := abs_le.mp (bS σ)
      have h4 := abs_le.mp (bf σ)
      have h5 : B * t^3 ≤ B * t := by
        refine mul_le_mul_of_nonneg_left ?_ B0
        nlinarith [sq_nonneg t, mul_nonneg ht (sq_nonneg t)]
      rw [abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left h4.1 ht, mul_le_mul_of_nonneg_left h4.2 ht]
    have : B * t^2 ≤ t * B := by nlinarith [mul_nonneg B0 ht]
    linarith [bR0 σ]
  have hw := continuous_twist (i := i) (j := j) u v J fun e => t * a e
  rw [cond_eq]
  refine (norm_integral_exp_le (m := orbitLaw h ι H σ) (η := 3 * (t * B))
    (w := fun y => twist u v J i j (fun e => t * a e) (move h ι y σ))
    (hw.comp (continuous_orbit h ι σ)).aestronglyMeasurable (by positivity) (by linarith)
    fun y => bw _).trans (Real.exp_le_exp.mpr ?_)
  have ig {g : (I → Spin N) → ℝ} (hg : Continuous g) := integrable_cond h ι hH hg σ
  have hc := cumulant_bound (m := orbitLaw h ι H σ) (ig cR) (ig cS) (ig (cR.pow 2)) (ig (cS.pow 2))
    (ig (cR.mul cS)) (ig (continuous_flow u v J a)) (ig ((continuous_flow u v J a).pow 2))
    (ig (continuous_cost u v J a)) ht h1 hB (fun y => bR _) (fun y => bR0 _) (fun y => bS _)
    fun y => bf _
  simp only [← hT] at hc
  rw [variance, cond_eq, cond_eq, cond_eq]
  have hk : 40 * (3 * (t * B))^3 = 1080 * (t*B)^3 := by ring
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle
end
