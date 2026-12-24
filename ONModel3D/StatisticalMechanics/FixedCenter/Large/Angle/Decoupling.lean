module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Modulus
import Mathlib.Tactic

/-! Integration over the angles of separate blocks,
uniform-phase-diagram/center/angle.md, lines 55–72, equation (2). The twisted
integral is compared with a real exponential moment of functions of single
blocks. The conditional variances may be truncated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle

open MeasureTheory PhaseDiagram LeeYang
open LayerBridge.Capacity (exchange)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {I E E₀ L K : Type}

/-- Blocks with separate sets of angles, together with a frame of edges
which do not read the angles of any block. -/
structure Blocks (I E E₀ L K : Type) where
  left : K → E → I
  right : K → E → I
  site : K → L → I
  frameLeft : E₀ → I
  frameRight : E₀ → I
  separate : ∀ k l, k ≠ l → ∀ e y, site l y ≠ left k e ∧ site l y ≠ right k e
  frame : ∀ k e y, site k y ≠ frameLeft e ∧ site k y ≠ frameRight e

theorem steady_of_edges (h : i ≠ j) {A : Type*} {ι : L → I} {u v : E → I}
    {F : (E → Spin N × Spin N) → A} (hu : ∀ e y, ι y ≠ u e ∧ ι y ≠ v e) :
    Steady h ι fun σ : I → Spin N => F fun e => (σ (u e), σ (v e)) := fun y σ => by
  refine congrArg F (funext fun e => ?_)
  rw [move_of_notMem h ι y σ fun l => (hu e l).1, move_of_notMem h ι y σ fun l => (hu e l).2]

variable [Fintype E] [Fintype L]

theorem continuous_exchange (u v : E → I) (J : E → ℝ) : Continuous (exchange (N := N) u v J) :=
  continuous_finsetSum _ fun e _ => continuous_const.mul
    ((continuous_subtypeVal.comp (continuous_apply (u e))).inner (𝕜 := ℝ)
      (continuous_subtypeVal.comp (continuous_apply (v e))))

namespace Blocks

variable (M : Blocks I E E₀ L K) (h : i ≠ j) (J : E → ℝ)

/-- The conditional variance of the current of one block. -/
def fluct (a : E → ℝ) (k : K) (σ : I → Spin N) : ℝ :=
  variance h (M.site k) (exchange (M.left k) (M.right k) J)
    (flow (M.left k) (M.right k) J i j a) σ

/-- The contact term of a block with its truncated conditional variance removed. -/
def reading (Λ : ℝ) (a : E → ℝ) (k : K) (σ : I → Spin N) : ℝ :=
  cost (M.left k) (M.right k) J i j a σ - min (M.fluct h J a k σ) Λ

theorem continuous_fluct (a : E → ℝ) (k : K) : Continuous (M.fluct h J a k) :=
  continuous_variance h _ (continuous_exchange _ _ _) (continuous_flow _ _ _ _)

theorem continuous_reading (Λ : ℝ) (a : E → ℝ) (k : K) : Continuous (M.reading h J Λ a k) :=
  (continuous_cost _ _ _ _).sub ((M.continuous_fluct h J a k).min continuous_const)

variable {J} {a : K → E → ℝ} {t B Λ : ℝ}

theorem norm_cond_block_le (hJ : ∀ e, 0 ≤ J e) (hs : ∑ e, J e ≤ B) (hB : 1 ≤ B) (ht : 0 ≤ t)
    (hb : 12 * (t * B) ≤ 1) (ha : ∀ k e, |a k e| ≤ 1) (k : K) (σ : I → Spin N) :
    ‖cond h (M.site k) (exchange (M.left k) (M.right k) J)
        (fun σ => Complex.exp (twist (M.left k) (M.right k) J i j (fun e => t * a k e) σ)) σ‖ ≤
      Real.exp (1100 * (t * B)^3) * cond h (M.site k) (exchange (M.left k) (M.right k) J)
        (fun σ => Real.exp (t^2 / 2 * M.reading h J Λ (a k) k σ)) σ := by
  let A := exchange (N := N) (M.left k) (M.right k) J
  let C := cost (M.left k) (M.right k) J i j (a k)
  let V := M.fluct h J (a k) k
  have hA : Continuous A := continuous_exchange _ _ _
  have hC : Continuous C := continuous_cost _ _ _ _
  have hV : Steady h (M.site k) V := variance_steady h _ _ _
  have hv : Steady h (M.site k) fun σ => Real.exp (-(t^2 / 2 * min (V σ) Λ)) := fun y σ => by
    dsimp only
    rw [hV y σ]
  refine (norm_cond_twist_le h (M.site k) hA hJ hs hB ht hb (ha k) σ).trans ?_
  rw [add_comm, Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have he (σ : I → Spin N) : Real.exp (t^2 / 2 * M.reading h J Λ (a k) k σ) =
      Real.exp (-(t^2 / 2 * min (V σ) Λ)) * Real.exp (t^2 / 2 * C σ) := by
    rw [← Real.exp_add]
    refine congrArg Real.exp ?_
    simp only [reading, C, V]
    ring
  simp only [he]
  have hm := cond_mul h (M.site k) (F := fun σ => Real.exp (t^2 / 2 * C σ)) hv A σ
  refine le_trans ?_ hm.ge
  have hj := exp_cond_le h (M.site k) hA (hC.const_mul (t^2/2)) σ
  have hl : cond h (M.site k) A (fun σ => t^2 / 2 * C σ) σ = t^2 / 2 * cond h (M.site k) A C σ := by
    simp only [cond_eq, integral_const_mul]
  rw [hl] at hj
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hj (Real.exp_pos _).le)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hmin : t^2 / 2 * min (V σ) Λ ≤ t^2 / 2 * V σ :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  have hd : t^2 / 2 * (cond h (M.site k) A C σ - V σ) =
      t^2 / 2 * cond h (M.site k) A C σ - t^2 / 2 * V σ := by ring
  change t^2 / 2 * (cond h (M.site k) A C σ - V σ) ≤ _
  linarith

variable [Fintype E₀]

theorem norm_frame_le (h : i ≠ j) {J₀ : E₀ → ℝ} (hJ : ∀ e, 0 ≤ J₀ e) {B₀ : ℝ} (hs : ∑ e, J₀ e ≤ B₀)
    (ht : 0 ≤ t) (h1 : t ≤ 1) {a₀ : E₀ → ℝ} (ha : ∀ e, |a₀ e| ≤ 1) (u₀ v₀ : E₀ → I)
    (σ : I → Spin N) :
    ‖Complex.exp (twist u₀ v₀ J₀ i j (fun e => t * a₀ e) σ)‖ ≤ Real.exp (B₀ * (2 * t^2)) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hx (e : E₀) : |t * a₀ e| ≤ t := by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_of_le_one_right ht (ha e)
  have hc (e : E₀) : |Real.cosh (t * a₀ e) - 1| ≤ 2 * t^2 := by
    have h3 := abs_le.mp (abs_cosh_sub_le ((hx e).trans h1))
    have h2 : (t * a₀ e)^2 ≤ t^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx e) 2
    have h4 : (t * a₀ e)^4 ≤ t^2 := by
      calc (t * a₀ e)^4 = ((t * a₀ e)^2)^2 := by ring
        _ ≤ (t^2)^2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
        _ ≤ t^2 := pow_le_of_le_one (sq_nonneg _) (pow_le_one₀ ht h1) two_ne_zero
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (t * a₀ e), sq_nonneg t]
  have hr : (twist u₀ v₀ J₀ i j (fun e => t * a₀ e) σ).re =
      ∑ e, J₀ e * (Real.cosh (t * a₀ e) - 1) * contact i j (σ (u₀ e)) (σ (v₀ e)) := by
    rw [twist, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.ofReal_re]
    ring
  rw [hr]
  exact (le_abs_self _).trans
    (abs_edges_le (fun e => abs_contact_le h _ _) hJ hs (by positivity) hc)

variable [Fintype I] [Fintype K] [DecidableEq K]

/-- The twisted integral is bounded by an exponential moment of block readings. -/
theorem norm_integral_twist_le {W : (I → Spin N) → ℝ} (hW : Continuous W)
    (hs : ∀ k, Steady h (M.site k) fun σ => W σ - exchange (M.left k) (M.right k) J σ)
    (hJ : ∀ e, 0 ≤ J e) (hB : ∑ e, J e ≤ B) (h1 : 1 ≤ B) (ht : 0 ≤ t) (hb : 12 * (t * B) ≤ 1)
    (ha : ∀ k e, |a k e| ≤ 1) {J₀ a₀ : E₀ → ℝ} {B₀ : ℝ} (hJ₀ : ∀ e, 0 ≤ J₀ e)
    (hB₀ : ∑ e, J₀ e ≤ B₀) (ha₀ : ∀ e, |a₀ e| ≤ 1) {q : (I → Spin N) → ℂ}
    (hq : ∀ σ, q σ = twist M.frameLeft M.frameRight J₀ i j (fun e => t * a₀ e) σ +
      ∑ k, twist (M.left k) (M.right k) J i j (fun e => t * a k e) σ) :
    ‖∫ σ, Real.exp (W σ) • Complex.exp (q σ) ∂prior I N‖ ≤
      Real.exp (B₀ * (2 * t^2) + Fintype.card K * (1100 * (t * B)^3)) *
        ∫ σ, Real.exp (W σ) * Real.exp (t^2 / 2 * ∑ k, M.reading h J Λ (a k) k σ) ∂prior I N := by
  let A (k : K) := exchange (N := N) (M.left k) (M.right k) J
  let F (k : K) (σ : I → Spin N) :=
    Complex.exp (twist (M.left k) (M.right k) J i j (fun e => t * a k e) σ)
  let G (σ : I → Spin N) := Complex.exp (twist M.frameLeft M.frameRight J₀ i j (fun e => t * a₀ e) σ)
  let D (k : K) (σ : I → Spin N) := Real.exp (t^2 / 2 * M.reading h J Λ (a k) k σ)
  have cA (k) : Continuous (A k) := continuous_exchange _ _ _
  have cF (k) : Continuous (F k) := (continuous_twist _ _ _ _).cexp
  have cG : Continuous G := (continuous_twist _ _ _ _).cexp
  have cD (k) : Continuous (D k) := ((M.continuous_reading h J Λ (a k) k).const_mul _).rexp
  have sA (k l) (hn : k ≠ l) : Steady h (M.site l) (A k) :=
    steady_of_edges h (F := fun p => ∑ e, J e * ⟪(p e).1.val, (p e).2.val⟫_ℝ) (M.separate k l hn)
  have sF (k l) (hn : k ≠ l) : Steady h (M.site l) (F k) :=
    steady_of_edges h (F := fun p => Complex.exp
      (((∑ e, J e * (Real.cosh (t * a k e) - 1) * contact i j (p e).1 (p e).2 : ℝ) : ℂ) +
        Complex.I * ((∑ e, J e * Real.sinh (t * a k e) * wedge i j (p e).1 (p e).2 : ℝ) : ℂ)))
      (M.separate k l hn)
  have sG (k) : Steady h (M.site k) G :=
    steady_of_edges h (F := fun p => Complex.exp
      (((∑ e, J₀ e * (Real.cosh (t * a₀ e) - 1) * contact i j (p e).1 (p e).2 : ℝ) : ℂ) +
        Complex.I * ((∑ e, J₀ e * Real.sinh (t * a₀ e) * wedge i j (p e).1 (p e).2 : ℝ) : ℂ)))
      (M.frame k)
  have sD (k l) (hn : k ≠ l) : Steady h (M.site l) (D k) := by
    have hf : Steady h (M.site l) (flow (M.left k) (M.right k) J i j (a k)) :=
      steady_of_edges h (F := fun p => ∑ e, J e * a k e * wedge i j (p e).1 (p e).2)
        (M.separate k l hn)
    have hc : Steady h (M.site l) (cost (M.left k) (M.right k) J i j (a k)) :=
      steady_of_edges h (F := fun p => ∑ e, J e * (a k e)^2 * contact i j (p e).1 (p e).2)
        (M.separate k l hn)
    have h2 : Steady h (M.site l) fun σ => (flow (M.left k) (M.right k) J i j (a k) σ)^2 :=
      fun y σ => congrArg (· ^ 2) (hf y σ)
    have hv : Steady h (M.site l) (M.fluct h J (a k) k) := fun y σ => by
      rw [fluct, variance, cond_steady_of h _ _ (sA k l hn) h2 y σ,
        cond_steady_of h _ _ (sA k l hn) hf y σ]
      rfl
    exact fun y σ => by simp only [D, reading, hc y σ, hv y σ]
  have he (σ) : Complex.exp (q σ) = G σ * ∏ k, F k σ := by
    rw [hq, Complex.exp_add, Complex.exp_sum]
  simp only [he]
  rw [integral_prod_cond h hW cA cF cG hs sG sA sF Finset.univ]
  have h1' : t ≤ 1 := by nlinarith
  have hp (σ) : ‖Real.exp (W σ) • (G σ * ∏ k, cond h (M.site k) (A k) (F k) σ)‖ ≤
      Real.exp (B₀ * (2 * t^2) + Fintype.card K * (1100 * (t * B)^3)) *
        (Real.exp (W σ) • ((1:ℝ) * ∏ k, cond h (M.site k) (A k) (D k) σ)) := by
    rw [norm_smul, norm_mul, norm_prod, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul,
      smul_eq_mul, mul_left_comm (Real.exp (_ + _))]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [Real.exp_add, mul_assoc]
    refine mul_le_mul (norm_frame_le h hJ₀ hB₀ ht h1' ha₀ _ _ σ) ?_
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ =>
      M.norm_cond_block_le h hJ hB h1 ht hb ha (Λ := Λ) k σ).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_natCast_mul]
  have ic {f : (I → Spin N) → ℝ} (hf : Continuous f) : Integrable f (prior I N) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have cc (k) : Continuous (cond h (M.site k) (A k) (D k)) := continuous_cond h _ (cA k) (cD k)
  have cp : Continuous fun σ => Real.exp (W σ) • ((1:ℝ) * ∏ k, cond h (M.site k) (A k) (D k) σ) :=
    hW.rexp.smul (continuous_const.mul (continuous_finsetProd _ fun k _ => cc k))
  refine (norm_integral_le_of_norm_le ((ic cp).const_mul _) (ae_of_all _ hp)).trans_eq ?_
  rw [integral_const_mul]
  refine congrArg _ ?_
  have hr := integral_prod_cond h (𝕜 := ℝ) (G := fun _ => 1) hW cA cD continuous_const hs
    (fun _ _ _ => rfl) sA sD Finset.univ
  refine hr.symm.trans (integral_congr_ae (ae_of_all _ fun σ => ?_))
  dsimp only
  rw [one_mul, smul_eq_mul, Finset.mul_sum, Real.exp_sum]

end Blocks

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle
end
