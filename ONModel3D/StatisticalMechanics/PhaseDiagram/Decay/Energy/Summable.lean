module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Sum
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Shell

/-! Coercivity of the second moment gives both sums of summable/laplacian.md
(1): the sharp truncation at scale `n` telescopes to a bounded moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Filter
open Radial (rad lap square moment excess Coercive)
open scoped Topology

variable {G : Site → ℝ}

namespace Base

theorem excess_pos (h : Base 0 G) (j : ℕ) : 0 < excess G j := by
  rw [excess]
  split_ifs with hj
  · exact one_pos
  · have := h.inserted.axis_nonneg (t := 2^(j-3)) (by
      calc 2*1 = 2^1 := rfl
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega))
    positivity

theorem excess_bounded (h : Base 0 G) {C : ℝ}
    (hC : ∀ t : ℕ, 1 ≤ t → G (Decay.axis t) ≤ C / t) : ∃ B, ∀ j, excess G j ≤ B := by
  obtain ⟨A,hA⟩ := h.inserted_bound hC
  have hA0 : 0 ≤ A := by
    have h1 := (h.inserted.axis_nonneg (t := 2) le_rfl).trans (hA 2 le_rfl)
    by_contra hc
    exact absurd h1 (not_le.mpr (div_neg_of_neg_of_pos (not_le.mp hc) (by positivity)))
  refine ⟨1 + 32768 * A,fun j => ?_⟩
  rw [excess]
  split_ifs with hj
  · linarith
  obtain ⟨l,rfl⟩ : ∃ l, j = l + 3 := ⟨j-3,by omega⟩
  rw [Nat.add_sub_cancel]
  have h2 := hA (2^l) (by
    calc 2 = 2^1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega))
  refine add_le_add (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) ?_
  calc _ ≤ (32:ℝ)^(l+3) * (A / ((2^l : ℕ):ℝ)^5) := by gcongr
    _ = 32768 * A := by
      have : (32:ℝ)^l = ((2:ℝ)^l)^5 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
      push_cast
      rw [pow_add,this]
      field_simp
      ring

/-- The energies are summable. -/
theorem summable_excess (h : Base 0 G) {C : ℝ} (hC : ∀ t : ℕ, 1 ≤ t → G (Decay.axis t) ≤ C / t)
    (hco : Coercive G) : Summable (excess G) := by
  obtain ⟨B,hB⟩ := h.excess_bounded hC
  obtain ⟨A,hA⟩ := h.moment_bounded hC
  have hp := h.excess_pos
  by_contra hs
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun j => (hp j).le).mp hs
  have ht' := ht.comp (tendsto_add_atTop_nat 1)
  let P (n i : ℕ) : ℝ := if i ∈ Finset.range (n+1) then 1 else 0
  have hP (n : ℕ) (f : ℕ → ℝ) : ∑' i, P n i * f i = ∑ i ∈ Finset.range (n+1), f i := by
    rw [tsum_eq_sum (s := Finset.range (n+1)) fun i hi => by simp only [P,hi,ite_false,zero_mul]]
    exact Finset.sum_congr rfl fun i hi => by simp only [P,hi,ite_true,one_mul]
  have hzero (u : ℕ → ℝ) (K : ℝ) (h0 : ∀ n, 0 ≤ u n) (h1 : ∀ n, u n ≤ K) :
      Tendsto (fun n => u n / ∑' i, P n i * excess G i) atTop (𝓝 0) := by
    simp only [hP]
    refine squeeze_zero (fun n => div_nonneg (h0 n) (Finset.sum_nonneg fun i _ => (hp i).le))
      (fun n => div_le_div_of_nonneg_right (h1 n) (Finset.sum_nonneg fun i _ => (hp i).le))
      (ht'.const_div_atTop K)
  obtain ⟨δ,hδ,he⟩ := hco P (fun n i => by simp only [P]; split_ifs <;> norm_num)
    (fun n => summable_of_ne_finset_zero (s := Finset.range (n+1)) fun i hi => by
      simp only [P,hi,ite_false])
    (fun n => by
      rw [hP]
      exact Finset.sum_pos (fun i _ => hp i) ⟨0,by simp⟩)
    (fun m => by
      refine hzero _ B (fun n => tsum_nonneg fun i => mul_nonneg (abs_nonneg _) (hp _).le) fun n => ?_
      rw [tsum_eq_single n fun i hi => ?_]
      · simp only [P,Finset.mem_range]
        rw [ite_eq_right (by omega),ite_eq_left (by omega)]
        norm_num
        exact hB _
      · simp only [P,Finset.mem_range]
        rcases lt_or_gt_of_ne hi with hl | hl
        · rw [ite_eq_left (by omega),ite_eq_left (by omega),sub_self,abs_zero,zero_mul]
        · rw [ite_eq_right (by omega),ite_eq_right (by omega),sub_self,abs_zero,zero_mul])
    (by
      have hg : Summable fun i : ℕ => ((1/4:ℝ))^i := summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine hzero _ (∑' i : ℕ, (1/4:ℝ)^i) (fun n => tsum_nonneg fun i => ?_) fun n => ?_
      · simp only [P]; split_ifs <;> positivity
      · have hle (i : ℕ) : P n i / 4^i ≤ (1/4:ℝ)^i := by
          rw [one_div,inv_pow,div_eq_mul_inv]
          refine mul_le_of_le_one_left (by positivity) ?_
          simp only [P]; split_ifs <;> norm_num
        have h0 (i : ℕ) : 0 ≤ P n i / 4^i := by simp only [P]; split_ifs <;> positivity
        exact (Summable.of_nonneg_of_le h0 hle hg).tsum_le_tsum hle hg)
  simp only [hP] at he
  obtain ⟨n,hn,hl⟩ := (he.and (ht'.eventually_gt_atTop (2*A/δ))).exists
  rw [Finset.sum_range_sub] at hn
  have h1 := abs_le.mp (hA (n+1))
  have h2 := abs_le.mp (hA 0)
  rw [div_lt_iff₀ hδ] at hl
  simp only [Function.comp_apply] at hl
  linarith

/-- The first sum of summable/laplacian.md (1). -/
theorem summable_axis (h : Base 0 G) {C : ℝ} (hC : ∀ t : ℕ, 1 ≤ t → G (Decay.axis t) ≤ C / t)
    (hco : Coercive G) : Summable fun j : ℕ => 32^j * lap (lap G) (Decay.axis (2^j)) := by
  have h1 := (summable_nat_add_iff 6).mpr (h.summable_excess hC hco)
  rw [← summable_nat_add_iff 3]
  have hD (j : ℕ) : 0 ≤ lap (lap G) (Decay.axis (2^(j+3))) := h.inserted.axis_nonneg (by
    calc 2*1 = 2^1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega))
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (hD j)) (fun j => ?_) h1
  rw [excess,ite_eq_right (by omega),show j+6-3 = j+3 by omega]
  have h2 : (32:ℝ)^(j+3) ≤ 32^(j+6) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 := mul_le_mul_of_nonneg_right h2 (hD j)
  have h4 : (0:ℝ) ≤ (4^(j+6))⁻¹ := by positivity
  linarith

/-- The absolute second moment of summable/laplacian.md (1). -/
theorem summable_moment (h : Base 0 G) {C : ℝ} (hC : ∀ t : ℕ, 1 ≤ t → G (Decay.axis t) ≤ C / t)
    (hco : Coercive G) : Summable fun x : Site => (1 + square x) * |lap (lap G) x| := by
  obtain ⟨B,hB⟩ := h.inserted.bounded
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h1 := (h.summable_axis hC hco).mul_left (125*12)
  have h2 : Summable fun j : ℕ => if j = 0 then 125*12*B else
      125*12 * (32^j * lap (lap G) (Decay.axis (2^j))) := by
    rw [← summable_nat_add_iff 1] at h1 ⊢
    simpa using h1
  have h3 := (Radial.shell_sum (f := fun x => square x * |lap (lap G) x|)
    (fun x => mul_nonneg (Radial.square_nonneg x) (abs_nonneg _)) (by simp) h2 fun j => by
      have hterm (b : ℝ) (hb : ∀ x ∈ Radial.shell j, |lap (lap G) x| ≤ b) (hb0 : 0 ≤ b) :
          ∑ x ∈ Radial.shell j, square x * |lap (lap G) x| ≤ 125*12 * (32^j * b) := by
        have h4 : ∀ x ∈ Radial.shell j, square x * |lap (lap G) x| ≤ 12 * 4^j * b := by
          intro x hx
          have hr : (rad x : ℝ) ≤ 2 * 2^j := by
            have := (Radial.mem_shell.mp hx).2.le
            calc (rad x : ℝ) ≤ ((2^(j+1) : ℕ) : ℝ) := by exact_mod_cast this
              _ = _ := by push_cast; ring
          refine mul_le_mul ((Radial.square_le x).trans ?_) (hb x hx) (abs_nonneg _) (by positivity)
          calc 3 * (rad x : ℝ)^2 ≤ 3 * (2 * 2^j)^2 := by gcongr
            _ = 12 * 4^j := by rw [mul_pow,← pow_mul,mul_comm j,pow_mul]; norm_num; ring
        refine (Finset.sum_le_sum h4).trans ?_
        rw [Finset.sum_const,nsmul_eq_mul]
        calc _ ≤ 125 * 8^j * (12 * 4^j * b) := by
              gcongr
              exact Radial.card_shell j
          _ = _ := by
            rw [show (32:ℝ)^j = 8^j * 4^j by rw [← mul_pow]; norm_num]
            ring
      split_ifs with hj
      · subst hj
        simpa using hterm B (fun x _ => hB x) hB0
      · have h2j : 2*1 ≤ 2^j := by
          calc 2*1 = 2^1 := rfl
            _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
        refine hterm _ (fun x hx => ?_) (h.inserted.axis_nonneg h2j)
        have hr := (Radial.mem_shell.mp hx).1
        exact (h.inserted.dominated (h2j.trans hr)).trans (h.inserted.axis_antitone h2j hr)).1
  classical
  refine Summable.of_nonneg_of_le (fun x => by have := Radial.square_nonneg x; positivity) (fun x => ?_)
    ((h3.mul_left 2).add (summable_of_ne_finset_zero (s := {(0:Site)})
      (f := fun x => if x = 0 then |lap (lap G) 0| else 0) fun x hx => by
        simp only [Finset.mem_singleton] at hx
        simp [hx]))
  by_cases hx : x = 0
  · subst hx; simp
  · have hr : 1 ≤ rad x := Nat.pos_of_ne_zero fun h0 => hx (Radial.rad_eq_zero.mp h0)
    have h5 : 1 ≤ square x := by
      have := Radial.sq_rad_le (r := 1) hr
      simpa using this
    simp only [hx,ite_false,add_zero]
    nlinarith [abs_nonneg (lap (lap G) x)]

end Base

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
