module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Spike.Shell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Large readings of a cell which do not cancel in its neighbourhood. If
two distant cells have such readings with the same sign of the
neighbourhood sums, then one of three rare things happens. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Finset StatisticalMechanics NonGaussian
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {m L l k : ℕ} {H ε δ : ℝ}

open scoped Classical in
@[expose] noncomputable def kept (ν : ProbabilityMeasure Ω) (m L k : ℕ) (H ε δ : ℝ) (σ : Ω) : ℝ :=
  if H < |level ν m σ| ∧ ε * |level ν m σ| ≤ δ * near ν m L σ then |level ν m σ|^k else 0

theorem kept_nonneg (σ : Ω) : 0 ≤ kept ν m L k H ε δ σ := by
  unfold kept
  split
  · positivity
  · exact le_rfl

theorem kept_le (σ : Ω) : kept ν m L k H ε δ σ ≤ |level ν m σ|^k := by
  unfold kept
  split
  · exact le_rfl
  · positivity

theorem kept_local (ν : ProbabilityMeasure Ω) (m L k : ℕ) (H ε δ : ℝ) : Local ((L+5)*(2*m+1)) (kept ν m L k H ε δ) := by
  have h₁ : Local ((L+5)*(2*m+1)) (level ν m) := (level_local ν m).mono (Nat.mul_le_mul_right _ (Nat.le_add_left 5 L))
  have h₂ := near_local ν m L
  obtain ⟨K,hK⟩ := h₁.bounded.2
  refine ⟨⟨Measurable.ite ?_ (h₁.bounded.1.abs.pow_const k) measurable_const,K^k,fun σ => ?_⟩,fun σ τ he => ?_⟩
  · exact (measurableSet_lt measurable_const h₁.bounded.1.abs).inter
      (measurableSet_le (measurable_const.mul h₁.bounded.1.abs) (measurable_const.mul h₂.bounded.1))
  · rw [abs_of_nonneg (kept_nonneg σ)]
    exact (kept_le σ).trans (pow_le_pow_left₀ (abs_nonneg _) (hK σ) k)
  · simp only [kept,h₁.reads he,h₂.reads he]

/-- Translate of the block by a cell. -/
@[expose] def around (y : Site) (L : ℕ) : Finset Site := move y (box L)

theorem mem_around {y u : Site} : u ∈ around y L ↔ ∀ j, -(L:ℤ) ≤ u j - y j ∧ u j - y j ≤ L := by
  rw [around,← add_sub_cancel y u,mem_move,mem_box_iff]
  simp only [add_sub_cancel,Pi.sub_apply]

theorem near_shift (ν : ProbabilityMeasure Ω) (m L : ℕ) (y : Site) (σ : Ω) :
    near ν m L (StatisticalMechanics.shift (cellAt m y) σ) = ∑ u ∈ around y L, item ν m u σ := by
  simp only [near,item_shift,around,move,sum_map]
  rfl

theorem item_zero (ν : ProbabilityMeasure Ω) (m : ℕ) (σ : Ω) : item ν m 0 σ = level ν m σ := by
  refine congrArg (level ν m) (funext fun x => congrArg σ (funext fun j => ?_))
  rw [Pi.add_apply,cellAt_apply]
  simp

open scoped Classical in
theorem pointwise {y : Site} (hL : L ≤ l) (hy : around y L ⊆ box l) (hd : Disjoint (box L) (around y L)) (hH : 0 < H) (hε : 0 < ε)
    (hδ : |δ| = 1) {U E : Ω → ℝ} (hU : ∀ σ, near ν m l σ = U σ + E σ) (σ : Ω) :
    kept ν m L k H ε δ σ * kept ν m L k H ε δ (StatisticalMechanics.shift (cellAt m y) σ) ≤
      (if ε*H/4 < |U σ| then kept ν m L k H ε δ σ * kept ν m L k H ε δ (StatisticalMechanics.shift (cellAt m y) σ) else 0) +
      (∑ u ∈ box l \ (box L ∪ around y L), |level ν m σ|^k * |item ν m y σ|^k * if ε*H/(4*(box l).card) < |item ν m u σ| then 1 else 0) +
      (4*|E σ|/ε)^(2*k) := by
  let K := kept ν m L k H ε δ σ * kept ν m L k H ε δ (StatisticalMechanics.shift (cellAt m y) σ)
  let far := box l \ (box L ∪ around y L)
  have hK : 0 ≤ K := mul_nonneg (kept_nonneg _) (kept_nonneg _)
  have hK' : K ≤ |level ν m σ|^k * |item ν m y σ|^k := mul_le_mul (kept_le _) (kept_le _) (kept_nonneg _) (by positivity)
  have hS : 0 ≤ ∑ u ∈ far, |level ν m σ|^k * |item ν m y σ|^k * if ε*H/(4*(box l).card) < |item ν m u σ| then 1 else 0 :=
    sum_nonneg fun u _ => mul_nonneg (by positivity) (by split <;> norm_num)
  have hE : 0 ≤ (4*|E σ|/ε)^(2*k) := by positivity
  change K ≤ (if ε*H/4 < |U σ| then K else 0) + _ + _
  by_cases h₁ : ε*H/4 < |U σ|
  · rw [ite_eq_left h₁]
    linarith only [hS,hE]
  rw [ite_eq_right h₁,zero_add]
  by_cases h₂ : ∃ u ∈ far, ε*H/(4*(box l).card) < |item ν m u σ|
  · obtain ⟨u,hu,h⟩ := h₂
    have hs := single_le_sum (f := fun u => |level ν m σ|^k * |item ν m y σ|^k * if ε*H/(4*(box l).card) < |item ν m u σ| then 1 else 0)
      (fun u _ => mul_nonneg (by positivity) (by split <;> norm_num)) hu
    simp only [ite_eq_left h,mul_one] at hs
    exact (hK'.trans hs).trans (le_add_of_nonneg_right hE)
  push Not at h₂
  refine le_trans ?_ (le_add_of_nonneg_left hS)
  by_cases h₃ : (H < |level ν m σ| ∧ ε * |level ν m σ| ≤ δ * near ν m L σ) ∧
      (H < |item ν m y σ| ∧ ε * |item ν m y σ| ≤ δ * ∑ u ∈ around y L, item ν m u σ)
  · obtain ⟨⟨a₁,a₂⟩,b₁,b₂⟩ := h₃
    have hsum : near ν m l σ = near ν m L σ + (∑ u ∈ around y L, item ν m u σ) + ∑ u ∈ far, item ν m u σ := by
      rw [near,near,← sum_union hd,add_comm]
      exact (sum_sdiff (union_subset (Critical.Cut.box_subset hL) hy)).symm
    have hcard : (0:ℝ) < (box l).card := Nat.cast_pos.mpr (card_pos.mpr ⟨0,mem_box_iff.mpr fun i => by simp⟩)
    have hfar : |∑ u ∈ far, item ν m u σ| ≤ ε*H/4 := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h₂).trans ?_)
      rw [sum_const,nsmul_eq_mul]
      have : (far.card:ℝ) ≤ (box l).card := by exact_mod_cast card_le_card sdiff_subset
      calc
        _ ≤ ((box l).card:ℝ) * (ε*H/(4*(box l).card)) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by field_simp
    have hu := hU σ
    have h₄ : δ * near ν m L σ + δ * (∑ u ∈ around y L, item ν m u σ) = δ * (U σ + E σ - ∑ u ∈ far, item ν m u σ) := by
      rw [← hu,hsum]
      ring
    have h₅ : δ * (U σ + E σ - ∑ u ∈ far, item ν m u σ) ≤ |U σ| + |E σ| + |∑ u ∈ far, item ν m u σ| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,hδ,one_mul]
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have h₆ := not_lt.mp h₁
    have hp := mul_pos hε hH
    have a₃ := mul_lt_mul_of_pos_left a₁ hε
    have b₃ := mul_lt_mul_of_pos_left b₁ hε
    have h₇ : ε * |level ν m σ| + ε * |item ν m y σ| ≤ ε*H/2 + |E σ| :=
      (add_le_add a₂ b₂).trans (h₄.trans_le (h₅.trans (by linarith only [h₆,hfar])))
    have a₄ : |level ν m σ| ≤ 4*|E σ|/ε := by
      rw [le_div_iff₀ hε,mul_comm]
      linarith only [h₇,a₃,b₃,hp]
    have b₄ : |item ν m y σ| ≤ 4*|E σ|/ε := by
      rw [le_div_iff₀ hε,mul_comm]
      linarith only [h₇,a₃,b₃,hp]
    refine hK'.trans ?_
    rw [two_mul,pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) a₄ k) (pow_le_pow_left₀ (abs_nonneg _) b₄ k) (by positivity) (by positivity)
  · have : K = 0 := by
      rcases not_and_or.mp h₃ with h | h
      · exact mul_eq_zero_of_left (ite_eq_right h) _
      · refine mul_eq_zero_of_right _ (ite_eq_right ?_)
        rwa [near_shift]
    rw [this]
    exact hE

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
