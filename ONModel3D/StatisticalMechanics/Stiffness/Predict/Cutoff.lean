module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Boundary
import Mathlib.Tactic

/-! The energy bound for a prediction across a collar, continuity/predict-ward.md,
(5). A rotation with rates between zero at the observed set and one at the
reading costs at most the energy of the rates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open MeasureTheory Function LayerBridge.Capacity
open LeeYang (prior mean)
open Markov (spins vectors)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] {N : ℕ+} {J : V → V → ℝ} {h : V → SpinSpace N}
  {e f : SpinSpace N}

/-- The torque of the bonds for the rates `c`. -/
def twist (J : V → V → ℝ) (e f : SpinSpace N) (c : V → ℝ) (σ : V → Spin N) : ℝ :=
  ∑ x, ∑ y, c x * J x y * current e f x y σ

theorem continuous_twist (c : V → ℝ) : Continuous (twist (N := N) J e f c) :=
  continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    continuous_const.mul (continuous_current x y)

/-- The product of two spins in the plane of `e` and `f`. -/
def planar (e f : SpinSpace N) (x y : V) (σ : V → Spin N) : ℝ :=
  coord e x σ * coord e y σ + coord f x σ * coord f y σ

omit [Fintype V] in
theorem continuous_planar (x y : V) : Continuous (planar (N := N) e f x y) :=
  ((continuous_coord e x).mul (continuous_coord e y)).add
    ((continuous_coord f x).mul (continuous_coord f y))

omit [Fintype V] in
theorem planar_le (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0) (x y : V) (σ : V → Spin N) :
    planar e f x y σ ≤ 1 := by
  have h1 := coord_sq_add_le he hf hef x σ
  have h2 := coord_sq_add_le he hf hef y σ
  rw [planar]
  nlinarith [sq_nonneg (coord e x σ - coord e y σ), sq_nonneg (coord f x σ - coord f y σ)]

/-- The energy of the rates. Each unordered pair counts once. -/
def energyOfRate (J : V → V → ℝ) (c : V → ℝ) : ℝ := (∑ x, ∑ y, J x y * (c x - c y) ^ 2) / 2

/-- A symmetric double sum of differences. -/
theorem sum_difference {A : V → V → ℝ} (hA : ∀ x y, A x y = A y x) (c : V → ℝ) :
    ∑ x, ∑ y, c x * (c x - c y) * A x y = (∑ x, ∑ y, A x y * (c x - c y) ^ 2) / 2 := by
  have h1 : ∑ x, ∑ y, c x * (c x - c y) * A x y = ∑ x, ∑ y, c y * (c y - c x) * A x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hA y x]
  have h2 : ∑ x, ∑ y, A x y * (c x - c y) ^ 2 = ∑ x, ∑ y, c x * (c x - c y) * A x y +
      ∑ x, ∑ y, c y * (c y - c x) * A x y := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [h2, ← h1]
  ring

section Plane

variable (hJ : ∀ x y, J x y = J y x) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0)
  (hh : ∀ x, ⟪e, h x⟫_ℝ = 0)

include hJ he hf hef in
theorem twist_varies (c : V → ℝ) : Varies (turnOf e f) c (twist J e f c) fun σ =>
    -((∑ x, ∑ y, J x y * planar e f x y σ * (c x - c y) ^ 2) / 2) := fun σ t => by
  have h1 (x y : V) := (((coord_varies_second hf hef c x).mul (coord_varies_first he hef c y)).add
    (((coord_varies_first he hef c x).mul (coord_varies_second hf hef c y)).const_mul (-1))).const_mul
      (c x * J x y)
  have h2 := (Varies.sum Finset.univ fun x => Varies.sum Finset.univ fun y => h1 x y) σ t
  have e1 : (fun r => twist J e f c (flow (turnOf e f) c r σ)) = fun r =>
      ∑ x, ∑ y, c x * J x y * (coord f x (flow (turnOf e f) c r σ) *
        coord e y (flow (turnOf e f) c r σ) + -1 * (coord e x (flow (turnOf e f) c r σ) *
          coord f y (flow (turnOf e f) c r σ))) := by
    funext r
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      rw [current]
      ring
  rw [e1]
  refine h2.congr_deriv ?_
  dsimp only
  rw [← sum_difference fun x y => by simp only [hJ x y, planar, mul_comm (coord _ x _)],
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [planar]
  ring

include hh in
theorem torque_eq_twist (c : V → ℝ) (σ : V → Spin N) : torque J h (turnOf e f) c σ =
    twist J e f c σ - probe e (fun x => c x * ⟪f, h x⟫_ℝ) σ := by
  rw [torque_plane hh, twist, probe, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_sub, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun y _ => by ring
  · ring

variable [DecidableEq V] (hJ0 : ∀ x y, 0 ≤ J x y)

include hJ he hf hef hh hJ0 in
/-- The second moment of the torque of the bonds. -/
theorem mean_twist_sq_le (hb : ∀ x, 0 ≤ ⟪f, h x⟫_ℝ) (c : V → ℝ) :
    mean (spins J h) (fun σ => twist J e f c σ ^ 2) ≤ energyOfRate J c := by
  have hH := Markov.continuous_spins J h
  let b (x : V) : ℝ := ⟪f, h x⟫_ℝ
  let q (x : V) : ℝ := c x * b x
  let T := twist (N := N) J e f c
  let P := probe (V := V) e q
  have cT : Continuous T := continuous_twist c
  have cP : Continuous P := continuous_probe e q
  have cd : Continuous fun σ : V → Spin N =>
      -((∑ x, ∑ y, J x y * planar e f x y σ * (c x - c y) ^ 2) / 2) :=
    ((continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      (continuous_const.mul (continuous_planar x y)).mul continuous_const).div_const 2).neg
  have hP : Varies (turnOf e f) c P fun σ => ∑ x, q x * (c x * coord f x σ) :=
    Varies.sum Finset.univ fun x => (coord_varies_first he hef c x).const_mul (q x)
  have cP' : Continuous fun σ : V → Spin N => ∑ x, q x * (c x * coord f x σ) :=
    continuous_finsetSum _ fun x _ =>
      continuous_const.mul (continuous_const.mul (continuous_coord f x))
  have h1 := mean_varies (h := h) hJ cT cd (twist_varies hJ he hf hef c)
  have h2 := mean_varies (h := h) hJ cP cP' hP
  simp only [torque_eq_twist hh, mul_sub] at h1 h2
  rw [mean_sub _ (cT.fun_mul cT) (cT.fun_mul cP) hH, mean_neg] at h1
  rw [mean_sub _ (cP.fun_mul cT) (cP.fun_mul cP) hH] at h2
  have h3 : mean (spins J h) (fun σ => T σ * P σ) = mean (spins J h) fun σ => P σ * T σ := by
    simp only [mul_comm]
  -- The terms of the field are the square of a difference in the path kernel.
  let K (x y : V) : ℝ := openKernel J h x y
  have hK (x y : V) : 0 ≤ K x y := openKernel_nonneg hJ0 x y
  have h4 : mean (spins J h) (fun σ => P σ * P σ) = ∑ x, ∑ y, q x * q y * K x y := by
    have c1 (x y : V) : Continuous fun σ : V → Spin N => q x * q y * (coord e x σ * coord e y σ) :=
      continuous_const.mul ((continuous_coord e x).mul (continuous_coord e y))
    have e1 (σ : V → Spin N) : P σ * P σ = ∑ x, ∑ y, q x * q y * (coord e x σ * coord e y σ) := by
      simp only [P, probe, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    simp only [e1]
    rw [mean_sum _ fun x => continuous_finsetSum _ fun y _ => c1 x y]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mean_sum _ (c1 x)]
    exact Finset.sum_congr rfl fun y _ => by rw [mean_const_mul, mean_coord_mul hJ he hh]
  have h5 : mean (spins J h) (fun σ => ∑ x, q x * (c x * coord f x σ)) =
      ∑ x, ∑ y, q x * c x * (K x y * b y) := by
    have c1 (x : V) : Continuous fun σ : V → Spin N => q x * (c x * coord f x σ) :=
      continuous_const.mul (continuous_const.mul (continuous_coord f x))
    rw [mean_sum _ c1]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e1 : mean (spins J h) (coord f x) = ∑ y, K x y * b y := mean_spin hJ f x
    rw [mean_const_mul, mean_const_mul, e1, ← Finset.mul_sum]
    ring
  have h6 : mean (spins J h) (fun σ => P σ * P σ) -
      mean (spins J h) (fun σ => ∑ x, q x * (c x * coord f x σ)) ≤ 0 := by
    have e1 := sum_difference (A := fun x y => b x * b y * K x y) (fun x y => by
      simp only [K, openKernel_symm hJ x y, mul_comm (b x)]) c
    have e2 : ∑ x, ∑ y, c x * (c x - c y) * (b x * b y * K x y) =
        mean (spins J h) (fun σ => ∑ x, q x * (c x * coord f x σ)) -
          mean (spins J h) (fun σ => P σ * P σ) := by
      rw [h4, h5]
      simp only [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        simp only [q]
        ring
    have e3 : 0 ≤ (∑ x, ∑ y, b x * b y * K x y * (c x - c y) ^ 2) / 2 :=
      div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (hb x) (hb y)) (hK x y)) (sq_nonneg _)) zero_le_two
    linarith
  have h7 : mean (spins J h) (fun σ =>
      (∑ x, ∑ y, J x y * planar e f x y σ * (c x - c y) ^ 2) / 2) ≤ energyOfRate J c := by
    refine mean_le hH (cd.neg.congr fun σ => neg_neg _) fun σ => ?_
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) zero_le_two
    exact mul_le_of_le_one_right (hJ0 x y) (planar_le he hf hef x y σ)
  have h8 : mean (spins J h) (fun σ => twist J e f c σ ^ 2) =
      mean (spins J h) fun σ => T σ * T σ := by simp only [T, sq]
  rw [h8]
  linarith

include hJ he hf hef hh hJ0 in
/-- Equation (5) of continuity/predict-ward.md. The rates vanish on the observed
set, lie between zero and one, and are one on the support of the reading. -/
theorem overlap_le_energy {S : Finset V} {t c : V → ℝ} (ht : ∀ x, 0 ≤ t x)
    (htb : ∀ x, t x ≤ ⟪f, h x⟫_ℝ) (hcS : ∀ x ∈ S, c x = 0) (hc : ∀ x, 0 ≤ c x)
    (hct : ∀ x, t x ≠ 0 → c x = 1) :
    overlap J h S (probe e t) (probe e t) ≤ energyOfRate J c := by
  have hH := Markov.continuous_spins J h
  have hb (x : V) : 0 ≤ ⟪f, h x⟫_ℝ := (ht x).trans (htb x)
  have cp := continuous_probe (N := N) e t
  let H := given J h S (probe e t)
  have cH : Continuous H := continuous_given S cp
  have cT := continuous_twist (N := N) (J := J) (e := e) (f := f) c
  let q (x : V) : ℝ := c x * ⟪f, h x⟫_ℝ
  have h1 := mean_varies (h := h) hJ cH continuous_const
    (Varies.of_dependsOn (B := turnOf e f) (g := c) (given_dependsOn S (probe e t)) hcS)
  simp only [torque_eq_twist hh, mul_sub] at h1
  rw [mean_const hH, zero_add, mean_sub _ (cH.fun_mul cT) (cH.fun_mul (continuous_probe e q)) hH] at h1
  have h2 : mean (spins J h) (fun σ => H σ * probe e q σ) =
      ∑ x, q x * mean (spins J h) fun σ => H σ * coord e x σ := by
    have c1 (x : V) : Continuous fun σ => q x * (H σ * coord e x σ) :=
      continuous_const.mul (cH.mul (continuous_coord e x))
    have e1 (σ : V → Spin N) : H σ * probe e q σ = ∑ x, q x * (H σ * coord e x σ) := by
      rw [probe, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    simp only [e1]
    rw [mean_sum _ c1]
    exact Finset.sum_congr rfl fun x _ => mean_const_mul _ _ _
  have h3 : overlap J h S (probe e t) (probe e t) ≤ mean (spins J h) fun σ => H σ * twist J e f c σ := by
    rw [sub_eq_zero.mp h1, h2, overlap_probe]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_
      (mean_given_probe_nonneg hJ hJ0 he hh ht x)
    by_cases hx : t x = 0
    · rw [hx]
      exact mul_nonneg (hc x) (hb x)
    · simp only [q, hct x hx, one_mul]
      exact htb x
  set v := overlap J h S (probe e t) (probe e t) with hv
  have hv0 : 0 ≤ v := by
    rw [hv, overlap_probe]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (ht j)
      (mean_given_probe_nonneg hJ hJ0 he hh ht j)
  have h4 : v ^ 2 ≤ v * energyOfRate J c := by
    have e1 : mean (spins J h) (fun σ => H σ ^ 2) = v := by
      simp only [hv, overlap, sq, H]
    refine (pow_le_pow_left₀ hv0 h3 2).trans ((sq_mean_mul_le cH cT).trans ?_)
    rw [e1]
    exact mul_le_mul_of_nonneg_left (mean_twist_sq_le hJ he hf hef hh hJ0 hb c) hv0
  rcases hv0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (hJ0 x y) (sq_nonneg _)) zero_le_two
  · rw [sq] at h4
    exact le_of_mul_le_mul_left h4 h0

end Plane

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
