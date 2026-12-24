module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Ward
import Mathlib.Tactic

/-! The local Ward inequality at the inner boundary of the observed set,
continuity/predict-ward.md, (4). The variation at an observed spin is read by
the increments of the prediction when one neighbor is observed as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open MeasureTheory Function LayerBridge.Capacity
open LeeYang (prior mean)
open Markov (spins vectors)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] {N : ℕ+} {J : V → V → ℝ} {h : V → SpinSpace N}

/-- The Cauchy inequality for the Gibbs mean. -/
theorem sq_mean_mul_le {F G : (V → Spin N) → ℝ} (hF : Continuous F) (hG : Continuous G) :
    mean (spins J h) (fun σ => F σ * G σ) ^ 2 ≤
      mean (spins J h) (fun σ => F σ ^ 2) * mean (spins J h) fun σ => G σ ^ 2 := by
  have hH := Markov.continuous_spins J h
  set a := mean (spins J h) fun σ => F σ ^ 2
  set b := mean (spins J h) fun σ => F σ * G σ
  set c := mean (spins J h) fun σ => G σ ^ 2
  have key (x : ℝ) : 0 ≤ c * (x * x) + (2 * b) * x + a := by
    have c1 : Continuous fun σ => x * x * G σ ^ 2 := continuous_const.mul (hG.pow 2)
    have c2 : Continuous fun σ => 2 * x * (F σ * G σ) := continuous_const.mul (hF.mul hG)
    have c3 : Continuous fun σ => F σ ^ 2 := hF.pow 2
    have h1 : 0 ≤ mean (spins J h) fun σ => x * x * G σ ^ 2 + 2 * x * (F σ * G σ) + F σ ^ 2 :=
      (mean_const hH 0).symm.trans_le (mean_mono hH continuous_const ((c1.fun_add c2).fun_add c3)
        fun σ => by nlinarith [sq_nonneg (x * G σ + F σ)])
    rw [mean_add _ (c1.fun_add c2) c3 hH, mean_add _ c1 c2 hH, mean_const_mul, mean_const_mul] at h1
    change 0 ≤ x * x * c + 2 * x * b + a at h1
    linarith
  have h2 := discrim_le_zero key
  rw [discrim] at h2
  nlinarith

section Plane

variable {e f : SpinSpace N} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0)
include he hf hef

omit [Fintype V] in
theorem coord_sq_add_le (x : V) (σ : V → Spin N) : coord e x σ ^ 2 + coord f x σ ^ 2 ≤ 1 := by
  have h1 : 0 ≤ ‖(σ x).val - (⟪e, (σ x).val⟫_ℝ • e + ⟪f, (σ x).val⟫_ℝ • f)‖ ^ 2 := sq_nonneg _
  have e1 : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have e2 : ⟪f, f⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hf, one_pow]
  have e3 : ⟪(σ x).val, (σ x).val⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  rw [← real_inner_self_eq_norm_sq] at h1
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, e1, e2, e3, hef, real_inner_comm e f, real_inner_comm e (σ x).val,
    real_inner_comm f (σ x).val] at h1
  simp only [coord]
  nlinarith

omit [Fintype V] in
theorem sq_current_le (x y : V) (σ : V → Spin N) : current e f x y σ ^ 2 ≤ 1 := by
  have h1 := coord_sq_add_le he hf hef x σ
  have h2 := coord_sq_add_le he hf hef y σ
  have h3 : current e f x y σ ^ 2 ≤ (coord e x σ ^ 2 + coord f x σ ^ 2) *
      (coord e y σ ^ 2 + coord f y σ ^ 2) := by
    rw [current]
    nlinarith [sq_nonneg (coord e x σ * coord e y σ + coord f x σ * coord f y σ)]
  refine h3.trans ((mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul 1))

end Plane

variable [DecidableEq V] {S : Finset V} {e f : SpinSpace N} {t : V → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem current_dependsOn {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    DependsOn (current (N := N) e f x y) (S : Set V) := fun σ τ hs => by
  simp only [current, coord_dependsOn e hx hs, coord_dependsOn e hy hs, coord_dependsOn f hx hs,
    coord_dependsOn f hy hs]

/-- The observed sites with an unobserved neighbor. -/
def frontier (J : V → V → ℝ) (S : Finset V) : Finset V := S.filter fun x => ∃ y ∉ S, J x y ≠ 0

/-- The bonds which leave the observed set, oriented outwards. -/
def outward (J : V → V → ℝ) (S : Finset V) : Finset (V × V) :=
  (S ×ˢ Sᶜ).filter fun p => J p.1 p.2 ≠ 0

variable (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
  (hef : ⟪e, f⟫_ℝ = 0) (hh : ∀ x, ⟪e, h x⟫_ℝ = 0)

include hJ hJ0 he hf hef hh in
/-- The variation at one observed site is read by the increments at its neighbors. -/
theorem mean_givenTurn_le {x : V} (hx : x ∈ S) (htx : t x = 0) :
    mean (spins J h) (givenTurn J h (turnOf e f) (Pi.single x 1) S (probe e t)
      fun σ => t x * coord f x σ) ≤ ∑ y ∈ Sᶜ, J x y *
        √(overlap J h (insert y S) (probe e t) (probe e t) - overlap J h S (probe e t) (probe e t)) := by
  have hH := Markov.continuous_spins J h
  have cp := continuous_probe (N := N) e t
  have cS := continuous_given (J := J) (h := h) S cp
  have cF' : Continuous fun σ : V → Spin N => t x * coord f x σ :=
    continuous_const.mul (continuous_coord f x)
  have hd : Varies (turnOf e f) (Pi.single x 1) (probe e t) fun σ => t x * coord f x σ := by
    have h2 := Varies.sum Finset.univ fun y =>
      (coord_varies_first he hef (Pi.single x 1) y).const_mul (t y)
    intro σ r
    refine (h2 σ r).congr_deriv ?_
    dsimp only
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
    simp
  let δ (σ : V → Spin N) : ℝ := probe e t σ - given J h S (probe e t) σ
  have cδ : Continuous δ := cp.sub cS
  have cc (y : V) := continuous_current (V := V) (N := N) (e := e) (f := f) x y
  -- Functions of the observed spins do not read the difference.
  have h0 {G : (V → Spin N) → ℝ} (hG : Continuous G) (hGS : DependsOn G (S : Set V)) :
      mean (spins J h) (fun σ => δ σ * G σ) = 0 := by
    simp only [δ, sub_mul]
    rw [mean_sub _ (cp.fun_mul hG) (cS.fun_mul hG) hH, mean_given_mul hG hGS cp, sub_self]
  have h1 : mean (spins J h) (givenTurn J h (turnOf e f) (Pi.single x 1) S (probe e t)
      fun σ => t x * coord f x σ) =
        mean (spins J h) fun σ => δ σ * torque J h (turnOf e f) (Pi.single x 1) σ := by
    have h2 := mean_varies (h := h) hJ cp cF' hd
    have h3 : mean (spins J h) (fun σ => t x * coord f x σ) = 0 := by
      rw [mean_const_mul, htx, zero_mul]
    rw [h3, zero_add] at h2
    rw [mean_givenTurn hJ cp cF' hd]
    simp only [δ, sub_mul]
    rw [mean_sub _ (cp.fun_mul continuous_torque) (cS.fun_mul continuous_torque) hH, h2, zero_sub]
  have h2 (σ : V → Spin N) : δ σ * torque J h (turnOf e f) (Pi.single x 1) σ =
      ∑ y, J x y * (δ σ * current e f x y σ) - ⟪f, h x⟫_ℝ * (δ σ * coord e x σ) := by
    rw [torque_plane hh, Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
    rw [Pi.single_eq_same, one_mul, mul_sub, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun y _ => by ring
    · ring
  have c1 (y : V) : Continuous fun σ => J x y * (δ σ * current e f x y σ) :=
    continuous_const.mul (cδ.mul (cc y))
  have c2 : Continuous fun σ => ⟪f, h x⟫_ℝ * (δ σ * coord e x σ) :=
    continuous_const.mul (cδ.mul (continuous_coord e x))
  rw [h1]
  simp only [h2]
  rw [mean_sub _ (continuous_finsetSum _ fun y _ => c1 y) c2 hH, mean_sum _ c1, mean_const_mul,
    h0 (continuous_coord e x) (coord_dependsOn e hx), mul_zero, sub_zero,
    ← Finset.sum_compl_add_sum S]
  have h3 : ∑ y ∈ S, mean (spins J h) (fun σ => J x y * (δ σ * current e f x y σ)) = 0 :=
    Finset.sum_eq_zero fun y hy => by
      rw [mean_const_mul, h0 (cc y) (current_dependsOn hx hy), mul_zero]
  rw [h3, add_zero]
  refine Finset.sum_le_sum fun y hy => ?_
  rw [mean_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hJ0 x y)
  have hST : S ⊆ insert y S := Finset.subset_insert y S
  have cT := continuous_given (J := J) (h := h) (insert y S) cp
  have hdc := current_dependsOn (N := N) (e := e) (f := f) (hST hx) (Finset.mem_insert_self y S)
  have h4 : mean (spins J h) (fun σ => δ σ * current e f x y σ) = mean (spins J h) fun σ =>
      (given J h (insert y S) (probe e t) σ - given J h S (probe e t) σ) * current e f x y σ := by
    simp only [δ, sub_mul]
    rw [mean_sub _ (cp.fun_mul (cc y)) (cS.fun_mul (cc y)) hH,
      mean_sub _ (cT.fun_mul (cc y)) (cS.fun_mul (cc y)) hH, mean_given_mul (cc y) hdc cp]
  rw [h4]
  refine Real.le_sqrt_of_sq_le ((sq_mean_mul_le (cT.fun_sub cS) (cc y)).trans ?_)
  rw [overlap_diff cp hST]
  have h5 : mean (spins J h) (fun σ => current e f x y σ ^ 2) ≤ 1 :=
    mean_le hH ((cc y).fun_pow 2) fun σ => sq_current_le he hf hef x y σ
  exact mul_le_of_le_one_right (sub_nonneg.mpr (overlap_mono cp hST)) h5

include hJ hJ0 he hf hef hh in
/-- Equation (4) of continuity/predict-ward.md. The reading does not meet the
observed set, and `D` bounds the total coupling of every site. -/
theorem boundary_prediction {s : V → ℝ} (ht : ∀ x, 0 ≤ t x) (hs : ∀ x, 0 ≤ s x)
    (hts : ∀ x, t x + s x ≤ ⟪f, h x⟫_ℝ) (htS : ∀ x ∈ S, t x = 0) {W : Set V}
    (htW : ∀ x, t x ≠ 0 → x ∈ W) (hsW : ∀ x, s x ≠ 0 → x ∉ W ∨ x ∈ S)
    (hW : ∀ x ∈ W, ∀ y ∉ W, J x y ≠ 0 → x ∈ S ∨ y ∈ S) {D : ℝ} (hD : ∀ x, ∑ y, J x y ≤ D) :
    (overlap J h S (probe e t) (probe e t) + ∑ j, s j * response J h t j) ^ 2 ≤
      D ^ 2 * (frontier J S).card * ∑ p ∈ outward J S,
        (overlap J h (insert p.2 S) (probe e t) (probe e t) -
          overlap J h S (probe e t) (probe e t)) := by
  let w (y : V) : ℝ := overlap J h (insert y S) (probe e t) (probe e t) -
    overlap J h S (probe e t) (probe e t)
  have hw (y : V) : 0 ≤ w y := sub_nonneg.mpr
    (overlap_mono (continuous_probe e t) (Finset.subset_insert y S))
  have h0 : 0 ≤ overlap J h S (probe e t) (probe e t) + ∑ j, s j * response J h t j := by
    refine add_nonneg ?_ (Finset.sum_nonneg fun j _ => mul_nonneg (hs j)
      (Finset.sum_nonneg fun x _ => mul_nonneg (ht x) (openKernel_nonneg hJ0 x j)))
    rw [overlap_probe]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (ht j)
      (mean_given_probe_nonneg hJ hJ0 he hh ht j)
  have h1 := (ward_prediction hJ hJ0 he hef hh ht hs hts htW hsW hW).1.trans
    (Finset.sum_le_sum fun x hx => mean_givenTurn_le hJ hJ0 he hf hef hh hx (htS x hx))
  have h2 : ∑ x ∈ S, ∑ y ∈ Sᶜ, J x y * √(w y) = ∑ p ∈ outward J S, J p.1 p.2 * √(w p.2) := by
    rw [← Finset.sum_product', outward, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp
    · rfl
    · rw [not_not.mp hp, zero_mul]
  have h3 : ∑ p ∈ outward J S, J p.1 p.2 ^ 2 ≤ D ^ 2 * (frontier J S).card := by
    have h4 : ∑ p ∈ outward J S, J p.1 p.2 ^ 2 ≤ ∑ x ∈ frontier J S, ∑ y, J x y ^ 2 := by
      rw [← Finset.sum_product']
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => sq_nonneg _
      simp only [outward, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
      simp only [frontier, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true]
      exact ⟨hp.1.1, p.2, hp.1.2, hp.2⟩
    refine h4.trans ((Finset.sum_le_card_nsmul _ _ (D ^ 2) fun x _ => ?_).trans_eq
      (by rw [nsmul_eq_mul, mul_comm]))
    exact (Finset.sum_sq_le_sq_sum_of_nonneg fun y _ => hJ0 x y).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun y _ => hJ0 x y) (hD x) 2)
  calc _ ≤ (∑ p ∈ outward J S, J p.1 p.2 * √(w p.2)) ^ 2 :=
        pow_le_pow_left₀ h0 (h1.trans_eq h2) 2
    _ ≤ (∑ p ∈ outward J S, J p.1 p.2 ^ 2) * ∑ p ∈ outward J S, √(w p.2) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ p ∈ outward J S, J p.1 p.2 ^ 2) * ∑ p ∈ outward J S, w p.2 := by
        simp only [Real.sq_sqrt (hw _)]
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun p _ => hw p.2)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
