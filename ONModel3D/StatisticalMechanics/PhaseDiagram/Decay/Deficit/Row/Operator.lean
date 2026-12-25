module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Gate

/-! The removal of rows and the restriction to intervals of times as operations on the
two factors, slow/far.md, the rectangular truncation of the finite variations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset
open Schatten (Bessel)

variable {R C J T Λ : Type} [Fintype R] [Fintype C] [Fintype J] [Fintype T] [Fintype Λ]


/-- The rows of a factor after the removal at their times. -/
def gated [DecidableEq R] (A : ℕ → Matrix R R ℝ) (β : ℝ) (time : T → ℕ) (U : Matrix T R ℝ) :
    Matrix T R ℝ := Matrix.of fun i => gate A β (time i) *ᵥ U i

open scoped Classical in
theorem gated_removal [DecidableEq R] {A : ℕ → Matrix R R ℝ} {β : ℝ} {K L : ℕ}
    (hA : ∀ j, (A j)ᵀ = A j) (hβ : 0 < β) {time : T → ℕ} (ht : ∀ i, time i ≤ K)
    (hL : #(losses A β K) < 2^L) : Removal (gated A β time) (2*(1 + L^2)) where
  add U U' := by
    ext i ρ
    exact congrFun (mulVec_add _ _ _) ρ
  total_le U := sum_le_sum fun i _ => gate_le hA hβ (time i) (U i)
  op U B hB hU := fun y => by
    let W : Matrix R (Fin (K+1) × R) ℝ := Matrix.of fun ρ γ => lost A β K γ ρ
    let c : Fin (K+1) × R → ℝ := fun γ => lost A β K γ ⬝ᵥ y
    have hw : Bessel (lost A β K) := lost_bessel hA hβ
    have hW : Op W 1 := (op_of_bessel hw).transpose zero_le_one
    have h1 : Op (U * W) B := by simpa using hU.mul hB hW
    have h2 := (h1.block time fun γ => γ.1.val).order hB (A₀ := losses A β K) (L := L)
      (fun i γ hγ => by
        have h3 : lost A β K γ = 0 := by simpa [losses] using hγ
        rw [Matrix.mul_apply]
        exact sum_eq_zero fun ρ _ => by simp [W, h3]) hL c
    have h3 : ∑ γ, c γ ^ 2 ≤ ∑ ρ, y ρ ^ 2 := by rw [← dot_self y]; exact hw y
    have h4 := (hU (gate A β K *ᵥ y)).trans
      (mul_le_mul_of_nonneg_left (gate_le hA hβ K y) hB)
    have h5 (i : T) : (gated A β time U *ᵥ y) i = (U *ᵥ (gate A β K *ᵥ y)) i +
        ((Matrix.of fun i γ => if time i < γ.1.val then (U * W) i γ else 0) *ᵥ c) i := by
      have h6 : gate A β (time i) *ᵥ y = gate A β K *ᵥ y +
          ∑ γ, (if time i < γ.1.val then c γ else 0) • lost A β K γ := by
        rw [gate, gate, sub_mulVec, sub_mulVec, peel_mulVec (ht i), peel_mulVec le_rfl,
          sub_add, ← sum_sub_distrib]
        congr 1
        refine sum_congr rfl fun γ _ => ?_
        rw [← sub_smul, ite_eq_left (Nat.le_of_lt_succ γ.1.isLt)]
        congr 1
        by_cases h : γ.1.val ≤ time i
        · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), sub_zero]
        · rw [ite_eq_right h, ite_eq_left (not_le.mp h), sub_self]
      have h7 : (gated A β time U *ᵥ y) i = U i ⬝ᵥ gate A β (time i) *ᵥ y := by
        rw [dot_mulVec_comm (gate_transpose hA hβ _)]; rfl
      rw [h7, h6, dotProduct_add, dotProduct_sum]
      congr 1
      refine sum_congr rfl fun γ _ => ?_
      rw [dotProduct_smul, smul_eq_mul]
      change _ = (if time i < γ.1.val then (U * W) i γ else 0) * c γ
      have h8 : (U * W) i γ = U i ⬝ᵥ lost A β K γ := Matrix.mul_apply ..
      rw [h8]
      split_ifs
      · exact mul_comm _ _
      · rw [zero_mul, zero_mul]
    calc _ ≤ ∑ i, (2 * (U *ᵥ (gate A β K *ᵥ y)) i ^ 2 + 2 * ((Matrix.of fun i γ =>
          if time i < γ.1.val then (U * W) i γ else 0) *ᵥ c) i ^ 2) := sum_le_sum fun i _ => by
            rw [h5]
            nlinarith [sq_nonneg ((U *ᵥ (gate A β K *ᵥ y)) i - ((Matrix.of fun i γ =>
              if time i < γ.1.val then (U * W) i γ else 0) *ᵥ c) i)]
      _ ≤ 2 * (B * ∑ ρ, y ρ ^ 2) + 2 * (L^2 * B * ∑ ρ, y ρ ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        have := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
        linarith
      _ = _ := by ring

open scoped Classical in
/-- The product with the family `X` on the rows of one segment inside one interval. -/
def cutoff (ok : T → Prop) (seg : T → Λ) (time : T → ℕ) (lo hi : J → ℕ) (X : Matrix C J ℝ)
    (V : Matrix T C ℝ) : Matrix T (J × Λ) ℝ := Matrix.of fun i p =>
  if ok i ∧ seg i = p.2 ∧ lo p.1 ≤ time i ∧ time i < hi p.1 then (V * X) i p.1 else 0

theorem cutoff_restriction (ok : T → Prop) (seg : T → Λ) (time : T → ℕ) {lo hi : J → ℕ}
    (hlo : ∀ l, lo l ≤ hi l) {X : Matrix C J ℝ} {b : ℝ} (hb : 0 ≤ b) (hX : Op X b)
    {J₀ : Finset J} (h0 : ∀ c, ∀ l ∉ J₀, X c l = 0) {L : ℕ} (hL : #J₀ < 2^L) :
    Restriction (cutoff ok seg time lo hi X) X (4 * L^2 * b) where
  add V V' := by
    ext i p
    simp only [cutoff, of_apply, Matrix.add_mul, Matrix.add_apply]
    split_ifs <;> simp
  total_le V := by
    classical
    refine sum_le_sum fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun l _ => ?_
    rw [sum_eq_single (seg i)]
    · simp only [cutoff, of_apply]
      split_ifs
      · rfl
      · simpa using sq_nonneg ((V * X) i l)
    · intro μ _ hμ
      simp only [cutoff, of_apply]
      rw [ite_eq_right fun h => hμ h.2.1.symm, zero_pow two_ne_zero]
    · simp
  op V B hB hV := fun c => by
    classical
    have hG : Op (V * X) (B * b) := hV.mul hB hX
    have hz (i : T) (l : J) (hl : l ∉ J₀) : (V * X) i l = 0 := by
      rw [Matrix.mul_apply]
      exact sum_eq_zero fun a _ => by rw [h0 a l hl, mul_zero]
    have h1 (e : J → ℝ) : ∑ i, (∑ l, if lo l ≤ time i ∧ time i < hi l then (V * X) i l * e l
        else 0)^2 ≤ 4 * L^2 * (B * b) * ∑ l, e l ^ 2 := by
      have h2 := (hG.block time hi).order (by positivity) hz hL e
      have h3 := (hG.block time lo).order (by positivity) hz hL e
      calc _ ≤ ∑ i, (2 * ((Matrix.of fun i l => if time i < hi l then (V * X) i l else 0) *ᵥ e) i ^ 2
            + 2 * ((Matrix.of fun i l => if time i < lo l then (V * X) i l else 0) *ᵥ e) i ^ 2) :=
            sum_le_sum fun i _ => by
              have h4 : (∑ l, if lo l ≤ time i ∧ time i < hi l then (V * X) i l * e l else 0) =
                  ((Matrix.of fun i l => if time i < hi l then (V * X) i l else 0) *ᵥ e) i -
                    ((Matrix.of fun i l => if time i < lo l then (V * X) i l else 0) *ᵥ e) i := by
                rw [mulVec, mulVec, dotProduct, dotProduct, ← sum_sub_distrib]
                refine sum_congr rfl fun l _ => ?_
                rw [of_apply, of_apply]
                have := hlo l
                split_ifs <;> first | omega | simp
              rw [h4]
              nlinarith [sq_nonneg (((Matrix.of fun i l => if time i < hi l then (V * X) i l else 0)
                *ᵥ e) i + ((Matrix.of fun i l => if time i < lo l then (V * X) i l else 0) *ᵥ e) i)]
        _ ≤ _ := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          linarith
    have h5 (i : T) : (cutoff ok seg time lo hi X V *ᵥ c) i ^ 2 ≤
        (∑ l, if lo l ≤ time i ∧ time i < hi l then (V * X) i l * c (l, seg i) else 0)^2 := by
      have h6 : (cutoff ok seg time lo hi X V *ᵥ c) i = if ok i then
          (∑ l, if lo l ≤ time i ∧ time i < hi l then (V * X) i l * c (l, seg i) else 0) else 0 := by
        rw [mulVec, dotProduct, Fintype.sum_prod_type]
        split_ifs with h7
        · refine sum_congr rfl fun l _ => ?_
          rw [sum_eq_single (seg i)]
          · simp [cutoff, h7]
          · intro μ _ hμ
            simp [cutoff, hμ.symm]
          · simp
        · exact sum_eq_zero fun l _ => sum_eq_zero fun μ _ => by simp [cutoff, h7]
      rw [h6]
      split_ifs
      · rfl
      · simpa using sq_nonneg _
    refine (sum_le_sum fun i _ => h5 i).trans ?_
    rw [← sum_fiberwise univ seg]
    calc _ ≤ ∑ μ, 4 * L^2 * (B * b) * ∑ l, c (l, μ) ^ 2 := sum_le_sum fun μ _ => by
          refine le_trans ?_ (h1 fun l => c (l, μ))
          refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_))
            (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
          rw [(mem_filter.mp hi).2]
      _ = _ := by
        rw [← mul_sum, Fintype.sum_prod_type, sum_comm]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
