module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Entrance

/-! Row comparison on a chain of neighboring blocks.
No normalization at the incoming vertex is needed, so this applies
unchanged at a first entrance with arbitrary exterior clocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace

open NonGaussian.Bridge
open Scaling.Thermal.Length
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E]
    (g : NonGaussian.Bridge.Graph I E) (q : I → ℝ)

def total (a : I) (T : Finset I) := ∑ i ∈ T, response g q a i

def Lower (T : Finset I) (k : ℝ) : Prop :=
  ∀ a i, i ∈ T → k * total g q a T ≤ T.card * response g q a i

variable {q} {a : I} {A B C : Finset I} {k d m U L : ℝ}

theorem Lower.pay (h : Lower g q C k) (hA : A ⊆ C) (hB : B ⊆ C)
    (hk : 0 ≤ k) (hL : 0 < L) (hC : (C.card:ℝ) ≤ L * B.card) :
    k/L * total g q a A ≤ total g q a B := by
  by_cases hb : B.Nonempty
  · have hp : 0 < (B.card:ℝ) := Nat.cast_pos.mpr hb.card_pos
    have ht : total g q a A ≤ total g q a C :=
      Finset.sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => response_nonneg ..
    have h₁ := Finset.sum_le_sum (s := B) fun i hi => h a i (hB hi)
    rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at h₁
    apply le_of_mul_le_mul_left _ (mul_pos hL hp)
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ht hk) hp.le).trans (h₁.trans
        (mul_le_mul_of_nonneg_right hC (Finset.sum_nonneg fun _ _ => response_nonneg ..))))
    field_simp
  have he : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hb
  have hc : C = ∅ := by
    rw [he,Finset.card_empty,Nat.cast_zero,mul_zero] at hC
    exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by exact_mod_cast hC))
  have ha : A = ∅ := Finset.subset_empty.mp (hc ▸ hA)
  simp [total,ha,he]

variable [DecidableEq I]

theorem lower (hm : 0 < m) (hU : 0 < U) (hq : ∀ x ∈ C, q x = 1)
    (hl : ∀ x ∈ C, ∀ y ∈ C, m ≤ response g q x y)
    (hu : ∀ x ∈ C, total g q x C ≤ U * C.card) :
    Lower g q C (m^2 / (16 * U^2)) := by
  intro a i hi
  have hc : 0 < (C.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i,hi⟩)
  have he := Remote.lower_mean g q id hm hU (Set.injOn_id (C : Set I)) hq hl hu a i hi
  rw [Jump.mean,← mul_div_assoc,div_le_iff₀ hc,mul_comm (response ..)] at he
  exact he

variable (T : ℕ → Finset I) {n : ℕ}

theorem chain (hk : 0 < k)
    (h : ∀ i < n, Lower g q (T i ∪ T (i+1)) k)
    (hc : ∀ i < n, (T i).card ≤ (T (i+1)).card) :
    (k/2)^n * total g q a (T 0) ≤ total g q a (T n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih (fun i hi => h i (by omega))
      (fun i hi => hc i (by omega))) (half_pos hk).le).trans ?_
    refine Lower.pay g (h n (by omega)) Finset.subset_union_left
      Finset.subset_union_right hk.le zero_lt_two ?_
    exact_mod_cast (Finset.card_union_le (T n) (T (n+1))).trans
      ((Nat.add_le_add_right (hc n (by omega)) _).trans_eq (two_mul _).symm)

def gain (d k L : ℝ) (n : ℕ) := min 1 ((k/2)^n) * (d/L)

theorem gain_pos (hd : 0 < d) (hk : 0 < k) (hL : 0 < L) (n : ℕ) :
    0 < gain d k L n := by unfold gain; positivity

theorem successful (D G : I → I → Prop) (V : I → Prop)
    (hq : 0 ≤ q) (ha : ¬ V a)
    (hd : 0 < d) (hk : 0 < k) (hL : 0 < L)
    (hh : Lower g q C d) (hC : (C.card:ℝ) ≤ L * (T 0).card)
    (ht : ∀ i ≤ n, T i ⊆ C) (hu : ∀ i ∈ T 0, V i)
    (hc : ∀ i < n, (T i).card ≤ (T (i+1)).card)
    (hl : ∀ j r, Entered g q V j r → ∀ i < n, Lower g r (T i ∪ T (i+1)) k)
    (he : ∀ j, V j → (∀ b ∈ T 0, Gate D G V j b) ∨ (∀ b ∈ T n, Gate D G V j b)) :
    ENNReal.ofReal (gain d k L n * total g q a C) ≤ row g q a C (event D G) := by
  have hp : 0 < min 1 ((k/2)^n) := by positivity
  have h₀ := Lower.pay (a := a) g hh (Finset.Subset.refl _) (ht 0 (Nat.zero_le n)) hd.le hL hC
  rw [gain,mul_assoc]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h₀ hp.le)).trans
    (compare D G g hq ha (T 0) C hu hp ?_)
  intro j r hr
  have hs : 0 ≤ total g r j (T 0) := Finset.sum_nonneg fun _ _ => response_nonneg ..
  rcases he j hr.inside with h|h
  · exact ⟨T 0,ht 0 (Nat.zero_le n),h,mul_le_of_le_one_left hs (min_le_left ..)⟩
  exact ⟨T n,ht n le_rfl,h,(mul_le_mul_of_nonneg_right (min_le_right ..) hs).trans
    (chain g T hk (hl j r hr) hc)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace
end
