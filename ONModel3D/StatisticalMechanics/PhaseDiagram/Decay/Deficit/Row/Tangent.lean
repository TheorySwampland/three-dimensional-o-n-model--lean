module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Layer
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Variation

/-! The family of all tangent vectors of one layer with their intervals of times,
slow/far.md (11), and the martingale of the layer on these rectangles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset
open Schatten (Bessel)

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq C]
  {N : ℕ → Matrix R C ℝ} {e : C → ℕ} {lam : ℝ} {σ K : ℕ}


/-- The tangent vectors of the layer `s`. -/
def tangent (N : ℕ → Matrix R C ℝ) (e : C → ℕ) (lam : ℝ) (K D s n : ℕ) :
    Matrix C ((Fin (K+1) × C) × Fin n) ℝ :=
  Matrix.of fun c l => piece (lost (cum N) lam K l.1) e D s l.2 c

theorem tangent_op (hlam : 0 < lam) {D s n L : ℕ} (hL : 2 * (#(losses (cum N) lam K) * n) < 2^L) :
    Op (tangent N e lam K D s n) ((2*L+1)^2) := by
  classical
  have hS : ∀ j, (cum N j)ᵀ = cum N j := fun j => gram_transpose _
  have h := interval_op (e := e) (q := fun γ t => label (lost (cum N) lam K γ) e D t/2^s)
    (y := fun i : Fin n => i.val+1) (A₀ := losses (cum N) lam K ×ˢ univ) (L := L)
    (lost_bessel hS hlam) (fun γ _ _ h => Nat.div_le_div_right (label_mono h))
    (fun i i' h => Fin.ext (Nat.succ_injective h)) (fun p hp c _ => by
      have h1 : p.1 ∉ losses (cum N) lam K := fun h' => hp (mem_product.mpr ⟨h', mem_univ _⟩)
      have h2 : lost (cum N) lam K p.1 = 0 := by simpa [losses] using h1
      rw [h2]; rfl) (by rwa [card_product, card_univ, Fintype.card_fin])
  convert h using 1
  ext c l
  simp only [tangent, piece, of_apply]

theorem tangent_total (hlam : 0 < lam) {D s n : ℕ} :
    total (tangent N e lam K D s n) ≤ #(losses (cum N) lam K) := by
  classical
  have hS : ∀ j, (cum N j)ᵀ = cum N j := fun j => gram_transpose _
  have hv : Bessel (lost (cum N) lam K) := lost_bessel hS hlam
  rw [← total_transpose, total, Fintype.sum_prod_type]
  have h1 (γ : Fin (K+1) × C) : ∑ i : Fin n, ∑ c, (tangent N e lam K D s n)ᵀ (γ,i) c ^ 2 ≤
      if γ ∈ losses (cum N) lam K then 1 else 0 := by
    have h2 : ∑ i : Fin n, ∑ c, (tangent N e lam K D s n)ᵀ (γ,i) c ^ 2 ≤
        ∑ c, lost (cum N) lam K γ c ^ 2 := by
      rw [sum_comm]
      refine sum_le_sum fun c _ => ?_
      by_cases h : ∃ i : Fin n, label (lost (cum N) lam K γ) e D (e c)/2^s = i+1
      · obtain ⟨i,hi⟩ := h
        rw [sum_eq_single i]
        · simp only [tangent, piece, transpose_apply, of_apply]
          rw [ite_eq_left hi]
        · intro i' _ hi'
          simp only [tangent, piece, transpose_apply, of_apply]
          rw [ite_eq_right fun h' => hi' (Fin.ext (by omega)), zero_pow two_ne_zero]
        · simp
      · refine (sum_eq_zero fun i _ => ?_).trans_le (sq_nonneg _)
        simp only [tangent, piece, transpose_apply, of_apply]
        rw [ite_eq_right fun h' => h ⟨i,h'⟩, zero_pow two_ne_zero]
    refine h2.trans ?_
    split_ifs with h
    · rw [← dot_self]; exact hv.self_le γ
    · have h3 : lost (cum N) lam K γ = 0 := by simpa [losses] using h
      simp [h3]
  exact (sum_le_sum fun γ _ => h1 γ).trans (by simp)

theorem tangent_columns {D s n : ℕ} : ∃ J₀ : Finset ((Fin (K+1) × C) × Fin n),
    (∀ c, ∀ l ∉ J₀, tangent N e lam K D s n c l = 0) ∧ #J₀ = #(losses (cum N) lam K) * n := by
  classical
  refine ⟨losses (cum N) lam K ×ˢ univ, fun c l hl => ?_, by
    rw [card_product, card_univ, Fintype.card_fin]⟩
  have h1 : l.1 ∉ losses (cum N) lam K := fun h' => hl (mem_product.mpr ⟨h', mem_univ _⟩)
  have h2 : lost (cum N) lam K l.1 = 0 := by simpa [losses] using h1
  simp only [tangent, of_apply, h2, piece_zero, Pi.zero_apply]

/-- The intervals of times of the tangent vectors. -/
theorem tangent_family [DecidableEq R] (hlam : 0 < lam) (hN : ∀ j, j < σ ∨ K ≤ j → N j = 0) {D s n L : ℕ}
    (hL : 2 * (#(losses (cum N) lam K) * n) < 2^L) {r : ℝ}
    (hr : (#(losses (cum N) lam K) : ℝ) ≤ r) :
    ∃ lo hi, Family σ K e (tangent N e lam K D s n) lo hi ((2*L+1)^2) r ∧
      ∀ {Λ : Type} [Fintype Λ] (A : ℕ → Matrix R R ℝ) (β : ℝ) (lab : ℕ → Λ) (ε : ℕ → ℝ), ∀ u ≤ K, ∀ p,
        ∑ j ∈ range u, coef N A e lab lam β K D n s j p * ε j =
          run A β lab (tangent N e lam K D s n) lo hi ε N u p := by
  classical
  let q : Fin (K+1) × C → ℕ → ℕ := fun γ t => label (lost (cum N) lam K γ) e D t
  have hq (γ) : Monotone (q γ) := fun _ _ h => label_mono h
  let P : (Fin (K+1) × C) × Fin n → ℕ → Prop := fun l j =>
    (l.1.1.val ≤ j ∧ q l.1 j/2^s = l.2.val ∧ l.2.val % 2 = 0) ∧ σ ≤ j ∧ j < K
  have hP (l) : ∃ a b, a ≤ b ∧ b ≤ K ∧ ∀ j, P l j ↔ a ≤ j ∧ j < b := by
    refine exists_interval (fun i j k hij hjk hi hk => ?_) fun j hj => hj.2.2
    refine ⟨⟨hi.1.1.trans hij, le_antisymm ?_ ?_, hi.1.2.2⟩, hi.2.1.trans hij, hjk.trans_lt hk.2.2⟩
    · exact (Nat.div_le_div_right (hq _ hjk)).trans hk.1.2.1.le
    · exact hi.1.2.1.symm.le.trans (Nat.div_le_div_right (hq _ hij))
  choose lo hi hle htop hiff using hP
  refine ⟨lo, hi, ⟨hle, htop, fun l h => ((hiff l (lo l)).mpr ⟨le_rfl,h⟩).2.1, fun l c h hc => ?_,
    by positivity, tangent_op hlam hL, (tangent_total hlam).trans hr⟩, fun A β lab ε u hu p => ?_⟩
  · have h1 := (hiff l (hi l - 1)).mpr ⟨by omega, by omega⟩
    have h2 : q l.1 (e c)/2^s = l.2.val+1 := by
      by_contra h3
      exact hc (by simp only [tangent, piece, of_apply]; exact ite_eq_right h3)
    by_contra! h3
    have h4 : q l.1 (e c)/2^s ≤ q l.1 (hi l - 1)/2^s :=
      Nat.div_le_div_right (hq _ (by omega))
    rw [h1.1.2.1] at h4
    omega
  · rw [run]
    refine sum_congr rfl fun j hj => ?_
    have hj := (mem_range.mp hj).trans_le hu
    rw [coef]
    by_cases h1 : σ ≤ j
    · have h2 : (lo p.1 ≤ j ∧ j < hi p.1) ↔ p.1.1.1.val ≤ j ∧ q p.1.1 j/2^s = p.1.2.val ∧
          p.1.2.val % 2 = 0 := by
        rw [← hiff p.1 j]; exact ⟨fun h => h.1, fun h => ⟨h,h1,hj⟩⟩
      simp only [h2, and_assoc, ite_mul, zero_mul]
      rfl
    · have h2 : N j = 0 := hN j (.inl (not_le.mp h1))
      simp [h2]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
