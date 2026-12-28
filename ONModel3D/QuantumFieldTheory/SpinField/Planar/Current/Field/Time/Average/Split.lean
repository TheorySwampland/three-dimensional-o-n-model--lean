module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average.Join
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum over all possible component lengths and orders. A positive
minimum length is used when the row has no ordinary endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average

open scoped Classical
variable {V : Type} {D : Finset Site} {k m d : ℕ} {P : Site → V}
    {B C : ℝ} {R S T : List V → ℝ → Prop}

def Fork (d : ℕ) (R S : List V → ℝ → Prop) (L : List V) (c : ℝ) : Prop :=
  ∃ (A M : List V) (a b : ℝ), L.Perm (A ++ M) ∧ d ≤ A.length ∧
    R A a ∧ S M b ∧ 0 ≤ a ∧ 0 ≤ b ∧ c ≤ a * b

def count (m : ℕ) : ℝ := (m.factorial : ℝ) * (m+1)

theorem count_ge (m : ℕ) : 1 ≤ count m := by
  have h : (1:ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  exact one_le_mul_of_one_le_of_one_le h (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem Packed.split (hk : k ≤ m) (hC : 0 ≤ C)
    (h : ∀ i j : ℕ, d ≤ i → i+j = k → ∃ b c : ℝ,
      Packed D P i R b ∧ Packed D P j S c ∧ b*c ≤ C) :
    Packed D P k (Fork d R S) (count m * C) := by
  let I := (Finset.range (k+1)).filter (d ≤ ·)
  have hu (i : ℕ) (hi : i ∈ I) : Packed D P k (Joined R S i) C := by
    obtain ⟨hl,hd⟩ := Finset.mem_filter.mp hi
    have he := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
    obtain ⟨b,c,hb,hc,ht⟩ := h i (k-i) hd he
    exact he ▸ ((hb.join hc).mono ht)
  have hn : (I.card : ℝ) ≤ (m:ℝ)+1 := by
    exact_mod_cast (Finset.card_filter_le _ _).trans
      ((Finset.card_range (k+1)).le.trans (Nat.succ_le_succ hk))
  have hv := (Packed.union I (Joined R S) (fun _ => C) hu).perm
  refine (hv.weaken ?_).mono ?_
  · rintro L c hl ⟨A,M,a,b,hp,hd,hr,hs,ha,hb,he⟩
    have he' := hp.length_eq
    rw [hl,List.length_append] at he'
    exact ⟨c,⟨_,hp,_,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hd⟩,
      A,M,a,b,rfl,rfl,hr,hs,ha,hb,he⟩,le_rfl⟩
  rw [Finset.sum_const,nsmul_eq_mul,count,mul_assoc]
  exact mul_le_mul (by exact_mod_cast Nat.factorial_le hk)
    (mul_le_mul_of_nonneg_right hn hC) (by positivity) (by positivity)

theorem Packed.add (h : Packed D P k R B) (g : Packed D P k S C)
    (ht : ∀ L c, L.length = k → T L c → ∃ a b, R L a ∧ S L b ∧ c ≤ a+b) :
    Packed D P k T (B+C) := by
  obtain ⟨f,hf,ha,hb⟩ := h
  obtain ⟨v,hv,he,hc⟩ := g
  refine ⟨fun x => f x + v x,fun x => add_nonneg (hf x) (hv x),?_,?_⟩
  · intro x c h
    obtain ⟨a,b,hr,hs,hh⟩ := ht _ _ (marks_length ..) h
    exact hh.trans (add_le_add (ha _ _ hr) (he _ _ hs))
  rw [Finset.sum_add_distrib]
  exact add_le_add hb hc

theorem Packed.sum {ι : Type} [Fintype ι] (F : ι → List V → ℝ → Prop) (b : ι → ℝ)
    (h : ∀ i, Packed D P k (F i) (b i))
    (ht : ∀ L c, L.length = k → T L c → ∃ a : ι → ℝ, (∀ i, F i L (a i)) ∧ c ≤ ∑ i, a i) :
    Packed D P k T (∑ i, b i) := by
  unfold Packed at h
  choose f hf ha hb using h
  refine ⟨fun x => ∑ i, f i x,fun _ => Finset.sum_nonneg fun _ _ => hf _ _,?_,?_⟩
  · intro x c h
    obtain ⟨a,hr,hh⟩ := ht _ _ (marks_length ..) h
    exact hh.trans (Finset.sum_le_sum fun i _ => ha i x _ (hr i))
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ => hb i

theorem Packed.allow_zero (h : Packed D P k R B) :
    Packed D P k (fun L c => c = 0 ∨ R L c) B := by
  obtain ⟨f,hf,ha,hb⟩ := h
  exact ⟨f,hf,fun x _ hh => hh.elim (fun he => he.le.trans (hf x)) (ha x _),hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average
end
