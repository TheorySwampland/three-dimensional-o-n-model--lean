module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Turn
import Mathlib.Tactic

/-! The local Ward inequality for a prediction from an observed set,
continuity/predict-ward.md, (3). The prediction is differentiated in the
observed spins, and the common rotation of all spins reads the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open MeasureTheory Function LayerBridge.Capacity
open LeeYang (prior mean)
open Markov (spins vectors)
open PhaseDiagram.Infrared (Generator hasDerivAt_integral_compact)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {h : V → SpinSpace N}
  {B : Generator N} {g : V → ℝ} {F F' : (V → Spin N) → ℝ} {S : Finset V}

omit [Fintype V] in
theorem splice_flow (hg : ∀ x ∉ S, g x = 0) (t : ℝ) (η σ : V → Spin N) :
    splice S η (flow B g t σ) = flow B g t (splice S η σ) := by
  funext x
  by_cases hx : x ∈ S
  · simp [splice, flow, hx]
  · rw [flow_of_rate_zero (hg x hx)]
    simp [splice, hx]

theorem moment_varies (hJ : ∀ x y, J x y = J y x) (hg : ∀ x ∉ S, g x = 0) (hF : Continuous F)
    (hF' : Continuous F') (hd : Varies B g F F') : Varies B g (Markov.moment J h S F)
      (Markov.moment J h S fun σ => F' σ + F σ * torque J h B g σ) := fun σ t => by
  have hH := Markov.continuous_spins J h
  have hs : Continuous fun η : V → Spin N => splice S η σ :=
    (Markov.continuous_splice S).comp (continuous_id.prodMk continuous_const)
  have hfl : Continuous fun p : ℝ × (V → Spin N) => flow B g p.1 (splice S p.2 σ) :=
    (continuous_flow B g).comp (f := fun p : ℝ × (V → Spin N) => (p.1, splice S p.2 σ))
      (continuous_fst.prodMk (hs.comp continuous_snd))
  let A (σ : V → Spin N) : ℝ := F σ * Real.exp (spins J h σ)
  let D (σ : V → Spin N) : ℝ := (F' σ + F σ * torque J h B g σ) * Real.exp (spins J h σ)
  have cA : Continuous A := hF.mul hH.rexp
  have cD : Continuous D := (hF'.add (hF.mul continuous_torque)).mul hH.rexp
  have h1 := hasDerivAt_integral_compact (μ := prior V N)
    (fun t η => A (flow B g t (splice S η σ))) (fun t η => D (flow B g t (splice S η σ)))
    (fun t => cA.comp (hfl.comp (continuous_const.prodMk continuous_id))) (cD.comp hfl)
    (fun t η => by
      refine ((hd (splice S η σ) t).fun_mul (spins_varies hJ h B g (splice S η σ) t).exp).congr_deriv ?_
      simp only [D]
      ring) t
  simp only [Markov.moment, splice_flow hg]
  exact h1

/-- The variation of a conditional mean under a rotation of the observed spins. -/
def givenTurn (J : V → V → ℝ) (h : V → SpinSpace N) (B : Generator N) (g : V → ℝ) (S : Finset V)
    (F F' : (V → Spin N) → ℝ) (σ : V → Spin N) : ℝ :=
  given J h S (fun σ => F' σ + F σ * torque J h B g σ) σ -
    given J h S F σ * given J h S (torque J h B g) σ

theorem continuous_givenTurn (hF : Continuous F) (hF' : Continuous F') :
    Continuous (givenTurn J h B g S F F') :=
  (continuous_given S (hF'.fun_add (hF.fun_mul continuous_torque))).sub
    ((continuous_given S hF).mul (continuous_given S continuous_torque))

theorem given_varies (hJ : ∀ x y, J x y = J y x) (hg : ∀ x ∉ S, g x = 0) (hF : Continuous F)
    (hF' : Continuous F') (hd : Varies B g F F') :
    Varies B g (given J h S F) (givenTurn J h B g S F F') := fun σ t => by
  have h1 := moment_varies (h := h) hJ hg hF hF' hd σ t
  have h2 := moment_varies (h := h) (B := B) hJ hg (F := fun _ => 1) (F' := fun _ => 0) continuous_const
    continuous_const (fun _ t => hasDerivAt_const t _) σ t
  have h3 := (Markov.moment_one_pos J h S (flow B g t σ)).ne'
  refine (h1.fun_div h2 h3).congr_deriv ?_
  simp only [givenTurn, given, zero_add, one_mul]
  field_simp

/-- The mean variation of a prediction is its pairing with the torque. -/
theorem mean_givenTurn (hJ : ∀ x y, J x y = J y x) (hF : Continuous F) (hF' : Continuous F')
    (hd : Varies B g F F') : mean (spins J h) (givenTurn J h B g S F F') =
      -mean (spins J h) fun σ => given J h S F σ * torque J h B g σ := by
  have hH := Markov.continuous_spins J h
  have cT := continuous_torque (J := J) (h := h) (B := B) (g := g)
  have cG : Continuous fun σ => F' σ + F σ * torque J h B g σ := hF'.fun_add (hF.fun_mul cT)
  have h1 : mean (spins J h) (given J h S fun σ => F' σ + F σ * torque J h B g σ) = 0 := by
    have h2 := mean_mul_given (J := J) (h := h) (S := S) (G := fun _ => 1) continuous_const
      (fun _ _ _ => rfl) cG
    simp only [one_mul] at h2
    refine h2.trans ?_
    rw [mean_add _ hF' (hF.fun_mul cT) hH]
    exact mean_varies hJ hF hF' hd
  have h2 := overlap_eq (J := J) (h := h) (S := S) hF cT
  rw [overlap] at h2
  change mean (spins J h) (fun σ => _ - _) = _
  rw [mean_sub _ (continuous_given S cG) ((continuous_given S hF).fun_mul (continuous_given S cT)) hH,
    h2]
  linarith

section Plane

variable {e f : SpinSpace N} {t : V → ℝ}

/-- A linear reading on the axis `e`. -/
def probe (e : SpinSpace N) (t : V → ℝ) (σ : V → Spin N) : ℝ := ∑ x, t x * coord e x σ

omit [DecidableEq V] in
theorem continuous_probe (e : SpinSpace N) (t : V → ℝ) : Continuous (probe e t) :=
  continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_coord e x)

/-- The response of the site `j` to the reading `t`. -/
def response (J : V → V → ℝ) (h : V → SpinSpace N) (t : V → ℝ) (j : V) : ℝ :=
  ∑ x, t x * openKernel J h x j

theorem mean_given_probe_mul (e : SpinSpace N) (t : V → ℝ) (j : V) :
    mean (spins J h) (fun σ => given J h S (probe e t) σ * coord e j σ) =
      ∑ x, t x * overlap J h S (coord e x) (coord e j) := by
  have cx (x : V) := continuous_coord (N := N) e x
  have c1 (x : V) : Continuous fun σ : V → Spin N => t x * coord e x σ :=
    continuous_const.mul (cx x)
  have h1 (σ : V → Spin N) : given J h S (probe e t) σ * coord e j σ =
      ∑ x, t x * (given J h S (coord e x) σ * coord e j σ) := by
    have h2 : given J h S (probe e t) σ = ∑ x, given J h S (fun σ => t x * coord e x σ) σ :=
      given_sum _ c1 σ
    rw [h2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [given_const_mul, mul_assoc]
  have c2 (x : V) : Continuous fun σ => given J h S (coord e x) σ * coord e j σ :=
    (continuous_given S (cx x)).mul (cx j)
  have c3 (x : V) : Continuous fun σ => t x * (given J h S (coord e x) σ * coord e j σ) :=
    continuous_const.mul (c2 x)
  simp only [h1]
  rw [mean_sum _ c3]
  exact Finset.sum_congr rfl fun x _ => by rw [mean_const_mul, overlap_eq (cx x) (cx j)]

theorem overlap_probe (e : SpinSpace N) (t : V → ℝ) : overlap J h S (probe e t) (probe e t) =
    ∑ j, t j * mean (spins J h) fun σ => given J h S (probe e t) σ * coord e j σ := by
  have cp := continuous_probe (N := N) e t
  have c1 (j : V) : Continuous fun σ => t j * (given J h S (probe e t) σ * coord e j σ) :=
    continuous_const.mul ((continuous_given S cp).mul (continuous_coord e j))
  rw [overlap_eq cp cp]
  have h1 (σ : V → Spin N) : given J h S (probe e t) σ * probe e t σ =
      ∑ j, t j * (given J h S (probe e t) σ * coord e j σ) := by
    rw [probe, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [h1]
  rw [mean_sum _ c1]
  exact Finset.sum_congr rfl fun j _ => mean_const_mul _ _ _

variable (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
  (hef : ⟪e, f⟫_ℝ = 0) (hh : ∀ x, ⟪e, h x⟫_ℝ = 0)
include hJ hJ0 he hh

theorem mean_given_probe_nonneg (ht : ∀ x, 0 ≤ t x) (j : V) :
    0 ≤ mean (spins J h) fun σ => given J h S (probe e t) σ * coord e j σ := by
  rw [mean_given_probe_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (ht x) (overlap_nonneg hJ he hh hJ0 S x j)

theorem mean_given_probe_le (ht : ∀ x, 0 ≤ t x) (j : V) :
    mean (spins J h) (fun σ => given J h S (probe e t) σ * coord e j σ) ≤ 2 * response J h t j := by
  rw [mean_given_probe_mul, response, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => (mul_le_mul_of_nonneg_left
    (overlap_le_two hJ he hh hJ0 S x j) (ht x)).trans_eq (by ring)

omit hJ0 in
include hef in
/-- The variations at the observed spins sum to the reading of the whole field. -/
theorem sum_givenTurn : ∑ x ∈ S, mean (spins J h) (givenTurn J h (turnOf e f) (Pi.single x 1) S
      (probe e t) fun σ => t x * coord f x σ) =
    ∑ j, ⟪f, h j⟫_ℝ * mean (spins J h) fun σ => given J h S (probe e t) σ * coord e j σ := by
  have hH := Markov.continuous_spins J h
  have cp := continuous_probe (N := N) e t
  have cg := continuous_given (J := J) (h := h) S cp
  let H := given J h S (probe e t)
  let P (g : V → ℝ) : ℝ := mean (spins J h) fun σ => H σ * torque J h (turnOf e f) g σ
  have h1 (x : V) : mean (spins J h) (givenTurn J h (turnOf e f) (Pi.single x 1) S (probe e t)
      fun σ => t x * coord f x σ) = -P (Pi.single x 1) := by
    refine mean_givenTurn hJ cp (continuous_const.mul (continuous_coord f x)) ?_
    have h2 := Varies.sum Finset.univ fun y =>
      (coord_varies_first he hef (Pi.single x 1) y).const_mul (t y)
    intro σ r
    refine (h2 σ r).congr_deriv ?_
    dsimp only
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
    simp
  have h2 (x : V) (hx : x ∉ S) : P (Pi.single x 1) = 0 := by
    have h3 := mean_varies (h := h) hJ cg continuous_const
      (Varies.of_dependsOn (B := turnOf e f) (g := Pi.single x 1) (given_dependsOn S (probe e t))
        fun y hy => by
          rw [Pi.single_eq_of_ne]
          exact ne_of_mem_of_not_mem (Finset.mem_coe.mp hy) hx)
    rwa [mean_const hH, zero_add] at h3
  have h3 : ∑ x, P (Pi.single x 1) = P 1 := by
    have h4 (g : V → ℝ) : P g = ∑ x, g x * mean (spins J h) fun σ => H σ *
        ⟪force J h (vectors σ) x, (turnOf e f).op (σ x).val⟫_ℝ := by
      have c1 (x : V) : Continuous fun σ => H σ *
          ⟪force J h (vectors σ) x, (turnOf e f).op (σ x).val⟫_ℝ :=
        cg.mul (((continuous_force x).comp Markov.continuous_vectors).inner
          ((turnOf e f).op.continuous.comp (continuous_subtypeVal.comp (continuous_apply x))))
      have c2 (x : V) : Continuous fun σ => g x * (H σ *
          ⟪force J h (vectors σ) x, (turnOf e f).op (σ x).val⟫_ℝ) := continuous_const.mul (c1 x)
      refine Eq.trans ?_ ((mean_sum Finset.univ c2).trans
        (Finset.sum_congr rfl fun x _ => mean_const_mul _ _ _))
      refine congrArg (mean (spins J h)) (funext fun σ => ?_)
      rw [torque, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    simp only [h4, Pi.one_apply, one_mul]
    exact Finset.sum_congr rfl fun x _ => by
      rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
      simp
  have h5 (σ : V → Spin N) : torque J h (turnOf e f) 1 σ = -∑ x, ⟪f, h x⟫_ℝ * coord e x σ := by
    rw [torque_plane hh]
    simp only [Pi.one_apply, one_mul, Finset.sum_sub_distrib]
    have h6 : ∑ x, ∑ y, J x y * current e f x y σ = 0 := by
      have h7 : ∑ x, ∑ y, J x y * current e f x y σ = -∑ x, ∑ y, J x y * current e f x y σ := by
        conv_lhs => rw [Finset.sum_comm]
        simp only [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          rw [hJ y x, current_swap]
          ring
      linarith
    rw [h6, zero_sub]
  have h6 : P 1 = -∑ j, ⟪f, h j⟫_ℝ * mean (spins J h) fun σ => H σ * coord e j σ := by
    have c1 (x : V) : Continuous fun σ => ⟪f, h x⟫_ℝ * (H σ * coord e x σ) :=
      continuous_const.mul (cg.mul (continuous_coord e x))
    have hs := (mean_sum (J := J) (h := h) Finset.univ c1).trans
      (Finset.sum_congr rfl fun x _ => mean_const_mul _ _ _)
    rw [← hs, ← mean_neg]
    refine congrArg (mean (spins J h)) (funext fun σ => ?_)
    rw [h5, mul_neg, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun x _ => by ring)
  simp only [h1, Finset.sum_neg_distrib]
  rw [Finset.sum_subset (Finset.subset_univ S) fun x _ hx => h2 x hx, h3, h6, neg_neg]

include hef in
/-- Equation (3) of continuity/predict-ward.md. The reading `t` and a further reading `s` fit
into the field on the second axis, and `S` separates their supports. -/
theorem ward_prediction {s : V → ℝ} (ht : ∀ x, 0 ≤ t x) (hs : ∀ x, 0 ≤ s x)
    (hts : ∀ x, t x + s x ≤ ⟪f, h x⟫_ℝ) {W : Set V} (htW : ∀ x, t x ≠ 0 → x ∈ W)
    (hsW : ∀ x, s x ≠ 0 → x ∉ W ∨ x ∈ S)
    (hW : ∀ x ∈ W, ∀ y ∉ W, J x y ≠ 0 → x ∈ S ∨ y ∈ S) :
    overlap J h S (probe e t) (probe e t) + ∑ j, s j * response J h t j ≤
        ∑ x ∈ S, mean (spins J h) (givenTurn J h (turnOf e f) (Pi.single x 1) S (probe e t)
          fun σ => t x * coord f x σ) ∧
      ∑ x ∈ S, mean (spins J h) (givenTurn J h (turnOf e f) (Pi.single x 1) S (probe e t)
          fun σ => t x * coord f x σ) =
        ∑ j, ⟪f, h j⟫_ℝ * mean (spins J h) (fun σ => given J h S (probe e t) σ * coord e j σ) ∧
      ∑ j, ⟪f, h j⟫_ℝ * mean (spins J h) (fun σ => given J h S (probe e t) σ * coord e j σ) ≤
        ∑ j, 2 * ⟪f, h j⟫_ℝ * response J h t j := by
  have hsum := sum_givenTurn (S := S) (t := t) hJ he hef hh
  have h0 := mean_given_probe_nonneg (S := S) hJ hJ0 he hh ht
  refine ⟨?_, hsum, Finset.sum_le_sum fun j _ => ?_⟩
  · rw [hsum, overlap_probe, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : s j * response J h t j =
        s j * mean (spins J h) fun σ => given J h S (probe e t) σ * coord e j σ := by
      by_cases hj : s j = 0
      · rw [hj, zero_mul, zero_mul]
      rw [mean_given_probe_mul, response]
      refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
      by_cases hx : t x = 0
      · rw [hx, zero_mul, zero_mul]
      · rw [overlap_of_separated hJ he hh hJ0 (htW x hx) (hsW j hj) hW]
    rw [h1, ← add_mul]
    exact mul_le_mul_of_nonneg_right (hts j) (h0 j)
  · have hb : 0 ≤ ⟪f, h j⟫_ℝ := (add_nonneg (ht j) (hs j)).trans (hts j)
    exact (mul_le_mul_of_nonneg_left (mean_given_probe_le hJ hJ0 he hh ht j) hb).trans_eq (by ring)

end Plane

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
