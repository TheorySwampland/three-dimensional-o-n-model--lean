module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Spike.Kept
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Spike.Weight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A large value of a weighted sum of cell readings. The largest single
reading either has another large one far away, or cancels up to the slow
change of the weights, or is kept by its neighbourhood. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Finset StatisticalMechanics NonGaussian
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {n m L k : ℕ} {H : ℝ}

/-- Constant for the neighbourhood of a cell. -/
@[expose] noncomputable def reachCost (L : ℕ) : ℝ := (12*L+1)*(box L).card+2

/-- The three contributions of one cell. -/
@[expose] noncomputable def share (ν : ProbabilityMeasure Ω) (n m L k : ℕ) (H : ℝ) (e : Site) (σ : Ω) : ℝ :=
  (∑ f ∈ box (4*n) \ around e L, ((box (4*n)).card:ℝ)^k * |item ν m e σ|^k *
    if H/((2*n+1)*(box (4*n)).card) < |item ν m f σ| then 1 else 0) + (reachCost L/(2*n+1))^k * |item ν m e σ|^k +
  reachCost L^k * (kept ν m L k H (1/(2*n+1)) 1 (StatisticalMechanics.shift (cellAt m e) σ) +
    kept ν m L k H (1/(2*n+1)) (-1) (StatisticalMechanics.shift (cellAt m e) σ))

private theorem reach_pos (L : ℕ) : 0 < reachCost L := by unfold reachCost; positivity

theorem share_nonneg (e : Site) (σ : Ω) : 0 ≤ share ν n m L k H e σ := by
  have h := reach_pos L
  refine add_nonneg (add_nonneg (sum_nonneg fun f _ => mul_nonneg (by positivity) (by split <;> norm_num)) (by positivity)) ?_
  exact mul_nonneg (by positivity) (add_nonneg (kept_nonneg _) (kept_nonneg _))

theorem cover (hL : 2*L ≤ 2*n+1) (hH : 0 < H) (σ : Ω) (hW : (box (4*n)).card * H < |∑ e ∈ box (4*n), weight n e * item ν m e σ|) :
    |∑ e ∈ box (4*n), weight n e * item ν m e σ|^k ≤ ∑ e ∈ box (4*n), share ν n m L k H e σ := by
  let Λ := box (4*n)
  let X (e : Site) := item ν m e σ
  let W := ∑ e ∈ Λ, weight n e * X e
  let P : ℝ := Λ.card
  let N : ℝ := 2*n+1
  let Q : ℝ := (box L).card
  let c := reachCost L
  have hc : 0 < c := reach_pos L
  have hc' : c = (12*L+1)*Q+2 := rfl
  have hN : 0 < N := by positivity
  have hN₁ : 1 ≤ N := by simp only [N]; linarith only [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have h0 : (0:Site) ∈ Λ := mem_box_iff.mpr fun i => by simp
  have hP : 0 < P := Nat.cast_pos.mpr (card_pos.mpr ⟨0,h0⟩)
  have hQ : 0 ≤ Q := Nat.cast_nonneg _
  have hL₀ : (0:ℝ) ≤ L := Nat.cast_nonneg L
  obtain ⟨e,he,hmax⟩ := exists_max_image Λ (fun e => |X e|) ⟨0,h0⟩
  let M := |X e|
  have hM₀ : 0 ≤ M := abs_nonneg _
  have hterm (f : Site) (hf : f ∈ Λ) : |weight n f * X f| ≤ M := by
    rw [abs_mul,abs_of_nonneg (weight_nonneg n f)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (weight_le_one n f)).trans (hmax f hf)
  have hWM : |W| ≤ P*M := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul]
  have hM : H < M := lt_of_mul_lt_mul_left (hW.trans_le hWM) hP.le
  have hMpos : 0 < M := hH.trans hM
  suffices h : |W|^k ≤ share ν n m L k H e σ from h.trans (single_le_sum (f := fun e => share ν n m L k H e σ) (fun e _ => share_nonneg e σ) he)
  have a₁ : 0 ≤ ∑ f ∈ Λ \ around e L, P^k * M^k * if H/(N*P) < |X f| then (1:ℝ) else 0 :=
    sum_nonneg fun f _ => mul_nonneg (by positivity) (by split <;> norm_num)
  have a₂ : 0 ≤ (c/N)^k * M^k := by positivity
  let K₁ := kept ν m L k H (1/N) 1 (StatisticalMechanics.shift (cellAt m e) σ)
  let K₂ := kept ν m L k H (1/N) (-1) (StatisticalMechanics.shift (cellAt m e) σ)
  have k₁ : 0 ≤ K₁ := kept_nonneg _
  have k₂ : 0 ≤ K₂ := kept_nonneg _
  have a₃ : 0 ≤ c^k * (K₁+K₂) := mul_nonneg (by positivity) (add_nonneg k₁ k₂)
  change |W|^k ≤ (∑ f ∈ Λ \ around e L, P^k * M^k * if H/(N*P) < |X f| then (1:ℝ) else 0) + (c/N)^k * M^k + c^k * (K₁+K₂)
  by_cases h₁ : ∃ f ∈ Λ \ around e L, H/(N*P) < |X f|
  · obtain ⟨f,hf,hh⟩ := h₁
    have hs := single_le_sum (f := fun f => P^k * M^k * if H/(N*P) < |X f| then (1:ℝ) else 0)
      (fun f _ => mul_nonneg (by positivity) (by split <;> norm_num)) hf
    simp only [ite_eq_left hh,mul_one,← mul_pow] at hs
    have := (pow_le_pow_left₀ (abs_nonneg _) hWM k).trans hs
    simp only [← mul_pow] at this ⊢
    simp only [← mul_pow] at a₂
    linarith only [this,a₂,a₃]
  push Not at h₁
  have hfar : |∑ f ∈ Λ \ around e L, weight n f * X f| ≤ M/N := by
    have h (f : Site) (hf : f ∈ Λ \ around e L) : |weight n f * X f| ≤ M/(N*P) := by
      rw [abs_mul,abs_of_nonneg (weight_nonneg n f)]
      exact ((mul_le_of_le_one_left (abs_nonneg _) (weight_le_one n f)).trans (h₁ f hf)).trans (div_le_div_of_nonneg_right hM.le (by positivity))
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    have : ((Λ \ around e L).card:ℝ) ≤ P := Nat.cast_le.mpr (card_le_card sdiff_subset)
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by field_simp)
  have hdiff (f : Site) (hf : f ∈ around e L) : |weight n f - weight n e| ≤ 6*L/N :=
    weight_near hL fun j => abs_le.mpr (mem_around.mp hf j)
  have hcard : ((Λ ∩ around e L).card:ℝ) ≤ Q := by
    have : (around e L).card = (box L).card := card_map _
    exact Nat.cast_le.mpr ((card_le_card inter_subset_right).trans this.le)
  have hslow : |∑ f ∈ Λ ∩ around e L, (weight n f - weight n e) * X f| ≤ Q*(6*L/N*M) := by
    have h (f : Site) (hf : f ∈ Λ ∩ around e L) : |(weight n f - weight n e) * X f| ≤ 6*L/N*M := by
      rw [abs_mul]
      exact mul_le_mul (hdiff f (mem_inter.mp hf).2) (hmax f (mem_inter.mp hf).1) (abs_nonneg _) (by positivity)
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  let F := ∑ f ∈ Λ ∩ around e L, X f
  have hF : |F| ≤ Q*M := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun f hf => hmax f (mem_inter.mp hf).1).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard hM₀
  have hsplit : W = weight n e * F + (∑ f ∈ Λ ∩ around e L, (weight n f - weight n e) * X f) + ∑ f ∈ Λ \ around e L, weight n f * X f := by
    rw [mul_sum,← sum_add_distrib,sum_congr rfl fun f _ => (by ring : weight n e * X f + (weight n f - weight n e) * X f = weight n f * X f)]
    exact (sum_inter_add_sum_sdiff Λ (around e L) _).symm
  have hWs : |W| ≤ weight n e * |F| + Q*(6*L/N*M) + M/N := by
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ hslow)) hfar)
    rw [abs_mul,abs_of_nonneg (weight_nonneg n e)]
  have small (h : |W| ≤ c/N*M) : |W|^k ≤ (∑ f ∈ Λ \ around e L, P^k * M^k * if H/(N*P) < |X f| then (1:ℝ) else 0) + (c/N)^k * M^k + c^k * (K₁+K₂) := by
    have := pow_le_pow_left₀ (abs_nonneg W) h k
    rw [mul_pow] at this
    linarith only [this,a₁,a₃]
  by_cases h₂ : around e L ⊆ Λ
  · have hFn : F = near ν m L (StatisticalMechanics.shift (cellAt m e) σ) := by
      rw [near_shift]
      exact sum_congr (inter_eq_right.mpr h₂) fun _ _ => rfl
    by_cases h₃ : |F| ≤ M/N
    · refine small (hWs.trans ?_)
      have h := (mul_le_of_le_one_left (abs_nonneg F) (weight_le_one n e)).trans h₃
      have e₁ : M/N + Q*(6*L/N*M) + M/N = (6*L*Q+2)/N*M := by ring
      have e₂ : (6*L*Q+2)/N*M ≤ c/N*M := by
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hN.le) hM₀
        rw [hc']
        nlinarith only [mul_nonneg hL₀ hQ,hQ]
      linarith only [h,e₁,e₂]
    · push Not at h₃
      have hbig : |W| ≤ c*M := by
        have h := mul_le_of_le_one_left (abs_nonneg F) (weight_le_one n e)
        have e₁ : 6*L/N*M ≤ 6*L*M := mul_le_mul_of_nonneg_right (div_le_self (by positivity) hN₁) hM₀
        have e₂ := mul_le_mul_of_nonneg_left e₁ hQ
        have e₃ : M/N ≤ M := div_le_self hM₀ hN₁
        rw [hc']
        nlinarith only [h,hWs,hF,e₂,e₃,mul_nonneg (mul_nonneg hL₀ hQ) hM₀,hM₀]
      have hpow := pow_le_pow_left₀ (abs_nonneg W) hbig k
      rw [mul_pow] at hpow
      have hkept : M^k ≤ K₁+K₂ := by
        rcases le_total 0 F with hs | hs
        · have : K₁ = M^k := ite_eq_left ⟨hM,by
            rw [one_mul,← hFn,one_div,inv_mul_eq_div]
            exact h₃.le.trans_eq (abs_of_nonneg hs)⟩
          linarith only [this,k₂]
        · have : K₂ = M^k := ite_eq_left ⟨hM,by
            rw [neg_one_mul,← hFn,one_div,inv_mul_eq_div]
            exact h₃.le.trans_eq (abs_of_nonpos hs)⟩
          linarith only [this,k₁]
      have := mul_le_mul_of_nonneg_left hkept (by positivity : 0 ≤ c^k)
      linarith only [this,hpow,a₁,a₂]
  · obtain ⟨g,hg,hg'⟩ := not_subset.mp h₂
    have hw : weight n e ≤ 6*L/N := by
      have h := hdiff g hg
      rw [weight_zero hg',zero_sub,abs_neg] at h
      exact (le_abs_self _).trans h
    refine small (hWs.trans ?_)
    have h := mul_le_mul hw hF (abs_nonneg _) (by positivity : 0 ≤ 6*L/N)
    have e₁ : 6*L/N*(Q*M) + Q*(6*L/N*M) + M/N = (12*L*Q+1)/N*M := by ring
    have e₂ : (12*L*Q+1)/N*M ≤ c/N*M := by
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hN.le) hM₀
      rw [hc']
      nlinarith only [mul_nonneg hL₀ hQ,hQ]
    linarith only [h,e₁,e₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
