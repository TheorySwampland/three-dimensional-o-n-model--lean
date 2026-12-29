module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Leibniz.Jet
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The binomial coefficient is absorbed by the Gevrey factorial.
Only a geometric sum remains when the first leg is separated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion

open Critical QFTInfra.Foundation MeasureTheory Set
open Finset
open UniqueCFT.Diamond (time)
open scoped ContDiff

private theorem factorial_bound {σ : ℝ} (hσ : 1 ≤ σ) {j k : ℕ} (hj : j ≤ k) :
    (k.choose j : ℝ) * (j.factorial : ℝ)^σ * ((k-j).factorial : ℝ)^σ ≤ (k.factorial : ℝ)^σ := by
  let P := (j.factorial : ℝ) * ((k-j).factorial : ℝ)
  have hP : 0 < P := by unfold P; positivity
  have he : (k.choose j : ℝ) * P = (k.factorial : ℝ) := by
    unfold P
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hle : P ≤ (k.factorial : ℝ) := by
    unfold P
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos k) (Nat.factorial_mul_factorial_dvd_factorial hj)
  have hpow (a : ℝ) (ha : 0 < a) : a^σ = a * a^(σ-1) := by
    nth_rw 1 [show σ = 1 + (σ-1) by ring]
    rw [Real.rpow_add ha, Real.rpow_one]
  calc
    _ = (k.choose j : ℝ) * P^σ := by
      unfold P
      rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
    _ = (k.factorial : ℝ) * P^(σ-1) := by rw [hpow P hP, ← mul_assoc, he]
    _ ≤ (k.factorial : ℝ) * (k.factorial : ℝ)^(σ-1) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hP.le hle (sub_nonneg.mpr hσ)) (by positivity)
    _ = _ := (hpow _ (by positivity)).symm

private theorem sum_two (k n : ℕ) :
    (∑ j ∈ range (k+1), (2:ℝ)^(k-j+n)) ≤ (2:ℝ)^(k+n+1) := by
  have he := sum_range_reflect (fun j => (2:ℝ)^(j+n)) (k+1)
  rw [Nat.add_sub_cancel] at he
  rw [he]
  simp_rw [pow_add _ _ n, ← sum_mul]
  have h := geom_sum_eq (by norm_num : (2:ℝ) ≠ 1) (k+1)
  have hl : (∑ j ∈ range (k+1), (2:ℝ)^j) ≤ (2:ℝ)^(k+1) := by
    rw [h, show (2:ℝ) - 1 = 1 by norm_num, div_one]
    exact sub_le_self _ zero_le_one
  refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq ?_
  rw [← pow_add, show k+1+n = k+n+1 by omega]

private theorem head_tail {n : ℕ} {u : Point 2 → ℝ} {v : Config 2 n → ℝ}
    (hu : Integrable u) (hv : Integrable v) :
    Integrable (fun x : Config 2 (n+1) => u (x 0) * v (fun i => x i.succ)) ∧
      (∫ x : Config 2 (n+1), u (x 0) * v (fun i => x i.succ)) = (∫ x, u x) * (∫ x, v x) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Point 2) 0
  have hm : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
  let F (x : Point 2 × Config 2 n) := u x.1 * v x.2
  have he : (fun x : Config 2 (n+1) => u (x 0) * v (fun i => x i.succ)) = F ∘ e := by
    funext x
    change u (x 0) * v (fun i => x i.succ) =
      u (x 0) * v (fun i => x ((0 : Fin (n+1)).succAbove i))
    simp only [Fin.zero_succAbove]
  rw [he]
  exact ⟨hm.integrable_comp_of_integrable (hu.mul_prod hv),
    (hm.integral_comp' F).trans (integral_prod_mul _ _)⟩

private theorem tensor_integrable {n : ℕ} (f : Fin n → RealTest)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (y : Config 2 n) (k : ℕ) :
    Integrable (fun x => ‖jet y k (fun z => ∏ i, f i (z i)) x‖) := by
  let G (z : Config 2 n) := ∏ i, f i (z i)
  have hG : ContDiff ℝ ∞ G :=
    contDiff_prod fun i _ => (f i).smooth ⊤ |>.comp (contDiff_apply ℝ _ i)
  have hK : IsCompact {z : Config 2 n | ∀ i, z i ∈ tsupport ⇑(f i)} :=
    isCompact_pi_infinite (fun i => (hf i).isCompact)
  have hGc : HasCompactSupport G := hK.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun z hz i => subset_tsupport _ (Function.mem_support.mpr
      (Finset.prod_ne_zero_iff.mp hz i (Finset.mem_univ i)))) hK.isClosed)
  have hJ (k : ℕ) : HasCompactSupport (jet y k G) := by
    induction k with
    | zero => exact hGc
    | succ k ih => exact ih.fderiv_apply ℝ y
  exact ((jet_smooth y hG k).continuous.integrable_of_hasCompactSupport (hJ k)).norm

set_option maxHeartbeats 500000 in
private theorem tensor_bound {B N σ : ℝ} (hB : 1 ≤ B) (hN : 0 ≤ N) (hσ : 1 ≤ σ)
    (n : ℕ) (f : Fin n → RealTest) (w : Fin n → ℝ) (hw : ∀ i, ‖w i‖ ≤ N)
    (hf : ∀ i, HasCompactSupport ⇑(f i))
    (hb : ∀ i j, (∫ x, ‖Gevrey.timeJet j (f i) x‖) ≤ B^(j+1) * (j.factorial : ℝ)^σ)
    (k : ℕ) :
    (∫ x, ‖jet (fun i => w i • time) k (fun z => ∏ i, f i (z i)) x‖) ≤
      B^n * (B*N)^k * (k.factorial : ℝ)^σ * (2:ℝ)^(k+n) := by
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  induction n generalizing k with
  | zero =>
    have hG : (fun x : Config 2 0 => ∏ i, f i (x i)) = fun _ => (1:ℝ) := by
      funext x
      simp
    rw [hG]
    cases k with
    | zero =>
      have hi : (∫ _ : Config 2 0, (1:ℝ)) = 1 := by
        simpa only [univ_eq_empty, Finset.prod_empty] using
          integral_fintype_prod_volume_eq_prod (E := fun _ : Fin 0 => Point 2) (fun _ _ => (1:ℝ))
      simp [jet, hi]
    | succ k =>
      have hz (x : Config 2 0) :
          jet (fun i => w i • time) (k+1) (fun _ => (1:ℝ)) x = 0 := by
        have he := congrFun (jet_line x (fun i => w i • time)
          (g := fun _ => (1:ℝ)) contDiff_const (k+1)) 0
        simpa only [zero_smul, add_zero, iteratedDeriv_const, Nat.succ_ne_zero, ite_false] using he.symm
      simp only [hz, norm_zero, integral_zero]
      positivity
  | succ n ih =>
    let U (j : ℕ) (x : Point 2) := ‖w 0 ^ j * Gevrey.timeJet j (f 0) x‖
    let V (j : ℕ) (x : Config 2 n) :=
      ‖jet (fun i => w i.succ • time) j (fun z => ∏ i, f i.succ (z i)) x‖
    let P (j : ℕ) (x : Config 2 (n+1)) := (k.choose j : ℝ) * (U j (x 0) * V (k-j) (fun i => x i.succ))
    have hU (j : ℕ) : Integrable (U j) := by
      have hc : HasCompactSupport (Gevrey.timeJet j (f 0)) :=
        (hf 0).isCompact.of_isClosed_subset (isClosed_tsupport _) (Gevrey.timeJet_support _ j)
      exact (((timeJet_smooth ((f 0).smooth ⊤) j).continuous.integrable_of_hasCompactSupport hc)
        |>.const_mul (w 0 ^ j)).norm
    have hV (j : ℕ) : Integrable (V j) :=
      tensor_integrable (fun i => f i.succ) (fun i => hf i.succ) _ j
    have hpair (j : ℕ) := head_tail (hU j) (hV (k-j))
    have hP (j : ℕ) : Integrable (P j) := (hpair j).1.const_mul _
    have hpoint (x : Config 2 (n+1)) :
        ‖jet (fun i => w i • time) k (fun z => ∏ i, f i (z i)) x‖ ≤ ∑ j ∈ range (k+1), P j x := by
      rw [jet_product_succ]
      refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
      simp only [P, U, V, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg (k.choose j)), mul_assoc]
    refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
      (integrable_finsetSum _ fun j _ => hP j) (.of_forall hpoint)).trans ?_
    rw [integral_finsetSum _ fun j _ => hP j]
    have hUbound (j : ℕ) : (∫ x, U j x) ≤ B * (B*N)^j * (j.factorial : ℝ)^σ := by
      simp only [U, norm_mul, norm_pow, integral_const_mul]
      refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hw 0) _) (hb 0 j)
        (integral_nonneg fun _ => norm_nonneg _) (by positivity)).trans_eq ?_
      rw [mul_pow, pow_succ B]
      ring
    have hVbound (j : ℕ) :
        (∫ x, V j x) ≤ B^n * (B*N)^j * (j.factorial : ℝ)^σ * (2:ℝ)^(j+n) :=
      ih (fun i => f i.succ) (fun i => w i.succ) (fun i => hw i.succ)
        (fun i => hf i.succ) (fun i j => hb i.succ j) j
    let A := B^(n+1) * (B*N)^k * (k.factorial : ℝ)^σ
    calc
      _ ≤ ∑ j ∈ range (k+1), A * (2:ℝ)^(k-j+n) := by
        refine sum_le_sum fun j hj => ?_
        have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
        unfold P
        rw [integral_const_mul, (hpair j).2]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul (hUbound j) (hVbound (k-j))
          (integral_nonneg fun _ => norm_nonneg _) (by positivity)) (Nat.cast_nonneg _)).trans ?_
        have hp : (B*N)^j * (B*N)^(k-j) = (B*N)^k := by
          rw [← pow_add, Nat.add_sub_of_le hj']
        calc
          _ = (B^(n+1) * (B*N)^k * (2:ℝ)^(k-j+n)) *
              ((k.choose j : ℝ) * (j.factorial : ℝ)^σ * ((k-j).factorial : ℝ)^σ) := by
            rw [← hp, pow_succ B]
            ring
          _ ≤ (B^(n+1) * (B*N)^k * (2:ℝ)^(k-j+n)) * (k.factorial : ℝ)^σ :=
            mul_le_mul_of_nonneg_left (factorial_bound hσ hj') (by positivity)
          _ = _ := by unfold A; ring
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_two k n) (by unfold A; positivity)

theorem jet_l1_bound {B σ : ℝ} (hB : 1 ≤ B) (hσ : 1 ≤ σ) {n : ℕ}
    (f : Fin n → RealTest) (hf : ∀ i, HasCompactSupport ⇑(f i))
    (hb : ∀ i j, (∫ x, ‖Gevrey.timeJet j (f i) x‖) ≤ B^(j+1) * (j.factorial : ℝ)^σ)
    (k : ℕ) :
    (∫ x, ‖jet (steps n) k (fun z => ∏ i, f i (z i)) x‖) ≤
      (2*B)^(k+n) * (n:ℝ)^k * (k.factorial : ℝ)^σ := by
  have hw (i : Fin n) : ‖(i.val:ℝ)+1‖ ≤ (n:ℝ) := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact_mod_cast Nat.succ_le_of_lt i.isLt
  refine (tensor_bound hB (Nat.cast_nonneg n) hσ n f (fun i => (i.val:ℝ)+1) hw hf hb k).trans_eq ?_
  rw [mul_pow (2:ℝ) B, mul_pow B, pow_add B]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion
end
