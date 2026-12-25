module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Prune.Pair
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The change of the centre in the tensor moments of a screened sample and the passage to
an earlier time. See non-gaussianity/positive/prune.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

/-- A sum over tables splits into the slots in `S` and the other slots. -/
theorem sum_split_slot (S : Finset J) (f : (S → I) → ℝ) (g : I → ℝ) :
    ∑ α : J → I, f (fun j => α j) * ∏ j ∈ Sᶜ, g (α j) = (∑ β, f β) * (∑ i, g i) ^ #Sᶜ := by
  classical
  have h1 (α : J → I) : ∏ j ∈ Sᶜ, g (α j) = ∏ j : {j // ¬ j ∈ S}, g (α j) :=
    (Finset.prod_subtype Sᶜ (fun j => mem_compl) fun j => g (α j))
  have h2 : (∑ i, g i) ^ #Sᶜ = ∑ γ : {j // ¬ j ∈ S} → I, ∏ j, g (γ j) := by
    have h := Finset.prod_univ_sum (fun _ : {j // ¬ j ∈ S} => (univ : Finset I)) fun _ i => g i
    rw [Finset.prod_const, Finset.card_univ, Fintype.piFinset_univ] at h
    rw [← h, Fintype.card_subtype_compl, Finset.card_compl, Fintype.card_coe]
  simp only [h1]
  rw [h2, Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← (Equiv.piEquivPiSubtypeProd
    (fun j => j ∈ S) fun _ => I).sum_comp]
  rfl

/-- The square sum of a shifted tensor. -/
theorem shift_sum {w σ : ℝ} (hw : 0 ≤ w) (hσ : 0 ≤ σ) (t : (S : Finset J) → (S → I) → ℝ)
    (ht : ∀ S, ∑ β, t S β ^ 2 ≤ w ^ (2 * #S)) {s : I → ℝ} (hs : ∑ i, s i ^ 2 ≤ σ ^ 2) :
    ∑ α : J → I, (∑ S : Finset J, t S (fun j => α j) * ∏ j ∈ Sᶜ, s (α j)) ^ 2 ≤
      (w + σ) ^ (2 * Fintype.card J) := by
  let v (S : Finset J) : EuclideanSpace ℝ (J → I) :=
    WithLp.toLp 2 fun α => t S (fun j => α j) * ∏ j ∈ Sᶜ, s (α j)
  have h1 (S : Finset J) : ‖v S‖ ≤ w ^ #S * σ ^ #Sᶜ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [EuclideanSpace.real_norm_sq_eq]
    have h2 (α : J → I) : (v S) α ^ 2 = t S (fun j => α j) ^ 2 * ∏ j ∈ Sᶜ, s (α j) ^ 2 := by
      simp only [v, mul_pow, Finset.prod_pow]
    simp only [h2]
    rw [sum_split_slot S (fun β => t S β ^ 2) fun i => s i ^ 2, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm #S, mul_comm #Sᶜ, pow_mul σ]
    exact mul_le_mul (ht S) (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hs _)
      (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _) (by positivity)
  have h3 : ‖∑ S, v S‖ ≤ (w + σ) ^ Fintype.card J := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun S _ => h1 S).trans_eq ?_)
    have h := Finset.sum_pow_mul_eq_add_pow w σ (univ : Finset J)
    rw [Finset.powerset_univ, Finset.card_univ] at h
    rw [← h]
    exact Finset.sum_congr rfl fun S _ => by rw [Finset.card_compl]
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  rw [EuclideanSpace.real_norm_sq_eq, ← pow_mul, mul_comm (Fintype.card J)] at h4
  refine le_trans (le_of_eq ?_) h4
  exact Finset.sum_congr rfl fun α _ => by simp [v]

variable {V Ω : Type} [MeasurableSpace Ω] {K k l : ℕ} {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Record K} {e : Record K → Ω → ℝ}
  {U : I → Ω → ℝ} {w σ : ℝ}

/-- The tensor moments around a new centre. -/
theorem shift_le (hq : Regular q μ) (he : ∀ ξ, Tame (e ξ)) (hU : ∀ i, Tame (U i)) (hw : 0 ≤ w)
    (hσ : 0 ≤ σ) {m c : I → ℝ} (hc : ∑ i, (m i - c i) ^ 2 ≤ σ ^ 2)
    (h : ∀ n ≤ Fintype.card J, P.pair q μ l (fun ξ₁ ω₁ ξ₂ ω₂ => e ξ₁ ω₁ * e ξ₂ ω₂ *
      (∑ i, (U i ω₁ - m i) * (U i ω₂ - m i)) ^ n) ξ ≤ w ^ (2 * n)) :
    ∑ α : J → I, P.cond q μ l (fun ξ ω => e ξ ω * ∏ j, (U (α j) ω - c (α j))) ξ ^ 2 ≤
      (w + σ) ^ (2 * Fintype.card J) := by
  have hm (i : I) (_ : Record K) : Tame fun ω => U i ω - m i := tame_sub_const (hU i) _
  refine le_trans (le_of_eq ?_) (shift_sum hw hσ (fun S β => P.cond q μ l
    (fun ξ ω => e ξ ω * ∏ j, (U (β j) ω - m (β j))) ξ) (fun S => ?_) hc)
  · refine Finset.sum_congr rfl fun α _ => ?_
    congr 1
    have h1 : (fun ξ ω => e ξ ω * ∏ j, (U (α j) ω - c (α j))) = fun ξ ω =>
        ∑ S : Finset J, (∏ j ∈ Sᶜ, (m (α j) - c (α j))) *
          (e ξ ω * ∏ j : S, (U (α j) ω - m (α j))) := by
      funext ξ ω
      have h2 (j : J) : U (α j) ω - c (α j) =
        (U (α j) ω - m (α j)) + (m (α j) - c (α j)) := by ring
      simp only [h2]
      rw [Finset.prod_add, Finset.powerset_univ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_coe_sort S fun j => U (α j) ω - m (α j), ← Finset.compl_eq_univ_sdiff]
      ring
    rw [h1, P.cond_sum (Φ := fun S ξ ω => (∏ j ∈ Sᶜ, (m (α j) - c (α j))) *
      (e ξ ω * ∏ j : S, (U (α j) ω - m (α j)))) hq _ fun S _ ξ =>
        ((he ξ).mul (tame_prod univ fun (j : S) _ =>
          hm (α j.val) ξ)).integrable.const_mul _]
    exact Finset.sum_congr rfl fun S _ => by rw [P.cond_smul, mul_comm]
  · have h3 := pair_pow (J := S) (P := P) (l := l) (ξ := ξ) hq he he hm hm
    rw [Fintype.card_coe] at h3
    have h4 := h #S (Finset.card_le_univ S)
    rw [h3] at h4
    simpa only [sq] using h4

theorem cond_le_block (hq : Regular q μ) {Φ : Record K → Ω → ℝ} {c : ℝ}
    (hΦ : ∀ ξ, Integrable (Φ ξ) μ) (h : ∀ ξ' ∈ block l ξ, ∀ ω, Φ ξ' ω ≤ c) :
    P.cond q μ l Φ ξ ≤ c := by
  classical
  have h1 : P.cond q μ l Φ ξ =
      P.cond q μ l (fun ξ' ω => if ξ' ∈ block l ξ then Φ ξ' ω else c) ξ :=
    P.cond_congr fun ξ' h' ω => (ite_eq_left h').symm
  rw [h1]
  refine P.cond_le hq (fun ξ' => ?_) fun ξ' ω => ?_
  · split_ifs
    · exact hΦ ξ'
    · exact integrable_const c
  · split_ifs with h2
    · exact h ξ' h2 ω
    · exact le_rfl

/-- The overlaps at an earlier time with a new centre. -/
theorem earlier_le (hq : Regular q μ) (he : ∀ ξ, Tame (e ξ)) (hU : ∀ i, Tame (U i)) (hw : 0 ≤ w)
    (hσ : 0 ≤ σ) (hkl : k ≤ l) {m : Record K → I → ℝ} {c : I → ℝ} (n : ℕ)
    (hc : ∀ η ∈ block k ξ, (∀ ξ' ∈ block l η, ∀ ω, e ξ' ω = 0) ∨
      ∑ i, (m η i - c i) ^ 2 ≤ σ ^ 2)
    (h : ∀ η, ∀ n' ≤ n, P.pair q μ l (fun ξ₁ ω₁ ξ₂ ω₂ => e ξ₁ ω₁ * e ξ₂ ω₂ *
      (∑ i, (U i ω₁ - m η i) * (U i ω₂ - m η i)) ^ n') η ≤ w ^ (2 * n')) :
    P.pair q μ k (fun ξ₁ ω₁ ξ₂ ω₂ => e ξ₁ ω₁ * e ξ₂ ω₂ *
      (∑ i, (U i ω₁ - c i) * (U i ω₂ - c i)) ^ n) ξ ≤ (w + σ) ^ (2 * n) := by
  have hm (i : I) (_ : Record K) : Tame fun ω => U i ω - c i := tame_sub_const (hU i) _
  have h1 := pair_pow (J := Fin n) (P := P) (l := k) (ξ := ξ) hq he he hm hm
  rw [Fintype.card_fin] at h1
  rw [h1]
  let T (α : Fin n → I) (η : Record K) : ℝ :=
    P.cond q μ l (fun ξ ω => e ξ ω * ∏ j, (U (α j) ω - c (α j))) η
  have h2 (α : Fin n → I) : P.cond q μ k (fun ξ ω => e ξ ω * ∏ j, (U (α j) ω - c (α j))) ξ *
      P.cond q μ k (fun ξ ω => e ξ ω * ∏ j, (U (α j) ω - c (α j))) ξ ≤
        P.cond q μ k (fun η _ => T α η ^ 2) ξ := by
    rw [← P.cond_cond hq hkl, ← sq]
    have h3 := P.cond_mul_sq_le (k := k) (ξ := ξ) (Φ := fun η _ => T α η) (Ψ := fun _ _ => 1) hq
      (fun _ => integrable_const _) (fun _ => integrable_const _) fun _ => integrable_const _
    simpa only [mul_one, one_pow, P.cond_const hq] using h3
  refine (Finset.sum_le_sum fun α _ => h2 α).trans ?_
  rw [← P.cond_sum hq _ fun _ _ _ => integrable_const _]
  refine cond_le_block hq (fun _ => integrable_const _) fun η hη _ => ?_
  rcases hc η hη with h3 | h3
  · have h4 (α : Fin n → I) : T α η = 0 := by
      refine (P.cond_congr (Ψ := fun _ _ => 0) fun ξ' h' ω => ?_).trans (P.cond_const hq 0)
      rw [h3 ξ' h' ω, zero_mul]
    simp only [h4]
    rw [Finset.sum_eq_zero fun _ _ => by norm_num]
    exact pow_nonneg (add_nonneg hw hσ) _
  · have h5 := shift_le (J := Fin n) (P := P) (l := l) (ξ := η) hq he hU hw hσ h3 (by
      rw [Fintype.card_fin]
      exact h η)
    rwa [Fintype.card_fin] at h5

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
