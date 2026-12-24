module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Local
import Mathlib.Tactic

/-! The pressure increase of a twisted quotient is bounded by an exponential
moment of cube readings, uniform-phase-diagram/center/angle.md, equation (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle

open MeasureTheory PhaseDiagram LeeYang
open LayerBridge.Capacity (exchange)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T}
  {β t Λ : ℝ} {m : ℕ}

/-- The part of a table on the quotient which is read by the cube at a position. -/
def restrict (p : Site →+ T) (m : ℕ) (a : T × Fin 3 → ℝ) (x : T) (b : ↥(touch m)) : ℝ :=
  a (chart p m x (left m b), b.val.2)

theorem action_eq_sum (β : ℝ) (p : Site →+ T) (σ : T → Spin N) :
    action β p σ = ∑ e : T × Fin 3, β * ⟪(σ e.1).val, (σ (target p e)).val⟫_ℝ := by
  rw [action, torusEnergy, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _

theorem continuous_action (β : ℝ) (p : Site →+ T) : Continuous (action (N := N) β p) :=
  continuous_const.mul (continuous_torusEnergy N p)

variable (hp : Function.Surjective p) (hm : ∀ x, p x = 0 → ∀ k, (m : ℤ) ∣ x k)
include hp hm

theorem action_steady (h : i ≠ j) (o : Fin 3 → ZMod m) (x : {t : T // residue p m t = o}) :
    Steady h ((blocks m hp hm o).site x) fun σ : T → Spin N => action β p σ -
      exchange ((blocks m hp hm o).left x) ((blocks m hp hm o).right x) (fun _ => β) σ := by
  classical
  let M := blocks m hp hm o
  intro y σ
  have he (τ : T → Spin N) : action β p τ - exchange (M.left x) (M.right x) (fun _ => β) τ =
      exchange M.frameLeft M.frameRight (fun _ => β) τ +
        ∑ z ∈ Finset.univ.erase x, exchange (M.left z) (M.right z) (fun _ => β) τ := by
    rw [action_eq_sum, sum_edges m hp hm o, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have hz (z : {t : T // residue p m t = o}) : (∑ b : ↥(touch m),
        β * ⟪(τ (chart p m z.val (left m b))).val,
          (τ (target p (chart p m z.val (left m b), b.val.2))).val⟫_ℝ) =
        exchange (M.left z) (M.right z) (fun _ => β) τ := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← chart_right]
      rfl
    simp only [hz]
    have h0 : (∑ e : Outer p m o, β * ⟪(τ e.val.1).val, (τ (target p e.val)).val⟫_ℝ) =
        exchange M.frameLeft M.frameRight (fun _ => β) τ := rfl
    rw [h0]
    ring
  dsimp only
  rw [he, he]
  congr 1
  · exact steady_of_edges h (F := fun q => ∑ e, β * ⟪(q e).1.val, (q e).2.val⟫_ℝ) (M.frame x) y σ
  · refine Finset.sum_congr rfl fun z hz => ?_
    exact steady_of_edges h (F := fun q => ∑ e, β * ⟪(q e).1.val, (q e).2.val⟫_ℝ)
      (M.separate z x (Finset.ne_of_mem_erase hz)) y σ

theorem twist_eq_sum (o : Fin 3 → ZMod m) (a : T × Fin 3 → ℝ) (σ : T → Spin N) :
    twist Prod.fst (target p) (fun _ => β) i j a σ =
      twist (blocks m hp hm o).frameLeft (blocks m hp hm o).frameRight (fun _ => β) i j
          (fun e => a e.val) σ +
        ∑ x : {t : T // residue p m t = o}, twist ((blocks m hp hm o).left x)
          ((blocks m hp hm o).right x) (fun _ => β) i j (restrict p m a x.val) σ := by
  have h1 := sum_edges m hp hm o (fun e : T × Fin 3 =>
    β * (Real.cosh (a e) - 1) * contact i j (σ e.1) (σ (target p e)))
  have h2 := sum_edges m hp hm o (fun e : T × Fin 3 =>
    β * Real.sinh (a e) * wedge i j (σ e.1) (σ (target p e)))
  simp only [← chart_right] at h1 h2
  simp only [twist, h1, h2, Complex.ofReal_add, Complex.ofReal_sum, Finset.sum_add_distrib,
    mul_add, Finset.mul_sum]
  exact add_add_add_comm _ _ _ _

/-- Equation (2), with truncated variances and explicit errors. -/
theorem ratio_le (h : i ≠ j) (hβ : 0 ≤ β) (hm0 : 2 ≤ m) (o : Fin 3 → ZMod m)
    (a : T × Fin 3 → ℝ) (ha : ∀ e, |a e| ≤ 1) (ht : 0 ≤ t)
    (hb : 36 * (t * ((β + 1) * m^3)) ≤ 1) (Λ : ℝ) :
    |ratio Prod.fst (target p) (fun _ => β) i j (action (N := N) β p) (fun e => t * a e)| ≤
      Real.exp (Fintype.card T * (36 * β * t^2 / m + 29700 * (β + 1)^3 * t^3 * m^6)) *
        mean (action (N := N) β p) (fun σ => Real.exp (t^2 / 2 *
          ∑ x : {t : T // residue p m t = o}, reading β h m Λ (restrict p m a x.val)
            (σ ∘ chart p m x.val))) := by
  classical
  let M := blocks m hp hm o
  have hm1 : (1:ℝ) ≤ (m:ℝ)^3 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m))
  let B : ℝ := 3 * ((β + 1) * m^3)
  have hB1 : 1 ≤ B := by nlinarith
  have hB : ∑ _e : ↥(touch m), β ≤ B := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hc : ((touch m).card : ℝ) ≤ 3 * m^3 := by exact_mod_cast card_touch_le m
    calc ((touch m).card : ℝ) * β ≤ 3 * m^3 * β := mul_le_mul_of_nonneg_right hc hβ
      _ ≤ B := by nlinarith
  have hbB : 12 * (t * B) ≤ 1 := by
    have : 12 * (t * B) = 36 * (t * ((β + 1) * m^3)) := by ring
    linarith
  have hB0 : ∑ _e : Outer p m o, β ≤ Fintype.card (Outer p m o) * β := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hq (σ : T → Spin N) := twist_eq_sum (β := β) (i := i) (j := j) hp hm o (fun e => t * a e) σ
  have hmain := M.norm_integral_twist_le h (J := fun _ => β) (a := fun x => restrict p m a x.val)
    (Λ := Λ) (continuous_action β p) (action_steady hp hm h o) (fun _ => hβ) hB hB1 ht hbB
    (fun x e => ha _) (J₀ := fun _ => β) (a₀ := fun e => a e.val) (fun _ => hβ) hB0
    (fun e => ha _) hq
  have hZ := LeeYang.partition_pos (H := action (N := N) β p) (continuous_action β p)
  have he : ratio Prod.fst (target p) (fun _ => β) i j (action (N := N) β p) (fun e => t * a e) =
      (∫ σ, Real.exp (action β p σ) • Complex.exp (twist Prod.fst (target p) (fun _ => β) i j
        (fun e => t * a e) σ) ∂prior T N).re / partition (action (N := N) β p) := by
    rw [ratio]
    congr 2
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    dsimp only
    rw [Complex.real_smul, mul_comm]
  rw [he, abs_div, abs_of_pos hZ, mean, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans (hmain.trans ?_)) hZ.le
  have hi : (∫ σ, Real.exp (action (N := N) β p σ) * Real.exp (t^2 / 2 *
      ∑ x, M.reading h (fun _ => β) Λ (restrict p m a x.val) x σ) ∂prior T N) =
      ∫ σ, Real.exp (t^2 / 2 * ∑ x : {t : T // residue p m t = o},
        reading β h m Λ (restrict p m a x.val) (σ ∘ chart p m x.val)) *
          Real.exp (action β p σ) ∂prior T N := by
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    dsimp only
    rw [mul_comm]
    simp only [M, blocks_reading]
  rw [hi]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hmpos : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hc1 := card_outer m hp hm hm0 o
  have hc2 : (Fintype.card {t : T // residue p m t = o} : ℝ) * m^3 = Fintype.card T := by
    exact_mod_cast card_offset m hp hm (by omega) o
  rw [mul_add]
  refine add_le_add ?_ (le_of_eq ?_)
  · calc (Fintype.card (Outer p m o) : ℝ) * β * (2 * t^2) =
          Fintype.card (Outer p m o) * (β * (2 * t^2)) := by ring
      _ ≤ 18 * Fintype.card T / m * (β * (2 * t^2)) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = Fintype.card T * (36 * β * t^2 / m) := by ring
  · rw [← hc2]
    simp only [B]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle
end
