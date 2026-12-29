module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer a record on the dyadic grid to the entire interval.
A first failed gain in a positive row is itself a record. Extracting
these failures makes the one-step criterion hold on every later scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start

open Filter

def price (ρ : ℝ) (D : ℝ → ℝ) (s k : ℕ) := ((2:ℝ)^k)^ρ * D ((2:ℝ)^k*s)

def record (ρ : ℝ) (D : ℝ → ℝ) (s k : ℕ) : Prop :=
  ∀ l ≤ k, price ρ D s l ≤ price ρ D s k

private theorem bracket {s : ℕ} {t : ℝ} (hs : (s:ℝ) ≤ t) (k : ℕ) (ht : t ≤ (2:ℝ)^k*s) :
    ∃ l ≤ k, (2:ℝ)^l*s ≤ t ∧ t ≤ 2*((2:ℝ)^l*s) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul] at ht
    exact ⟨0,le_rfl,by simpa using hs,by simpa using ht.trans (le_mul_of_one_le_left
      (Nat.cast_nonneg s) one_le_two)⟩
  | succ k ih =>
    rcases le_total t ((2:ℝ)^k*s) with h|h
    · obtain ⟨l,hl,he⟩ := ih h
      exact ⟨l,hl.trans (Nat.le_succ _),he⟩
    rw [pow_succ',mul_assoc] at ht
    exact ⟨k,Nat.le_succ _,h,ht⟩

theorem history {ρ : ℝ} {D : ℝ → ℝ} {s k : ℕ}
    (hρ : 0 < ρ) (hD : Antitone D) (h0 : ∀ t, 0 ≤ D t) (hs : 0 < s) (hr : record ρ D s k) :
    ∀ t : ℝ, s ≤ t → t ≤ (2:ℝ)^k*s →
      t^ρ * D t ≤ (2:ℝ)^ρ * ((2:ℝ)^k*s)^ρ * D ((2:ℝ)^k*s) := by
  intro t h₁ h₂
  obtain ⟨l,hl,ht,hb⟩ := bracket h₁ k h₂
  have ht' : 0 ≤ t := (Nat.cast_nonneg _).trans h₁
  calc
    _ ≤ (2*((2:ℝ)^l*s))^ρ * D ((2:ℝ)^l*s) :=
      mul_le_mul (Real.rpow_le_rpow ht' hb hρ.le) (hD ht) (h0 _) (by positivity)
    _ = (2:ℝ)^ρ * (s:ℝ)^ρ * price ρ D s l := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),price]
      ring
    _ ≤ (2:ℝ)^ρ * (s:ℝ)^ρ * price ρ D s k :=
      mul_le_mul_of_nonneg_left (hr _ hl) (by positivity)
    _ = _ := by
      rw [price,Real.mul_rpow (by positivity) (by positivity)]
      ring

private theorem through_record {b : ℕ → ℝ} {k : ℕ} {γ : ℝ} (hγ : 1 < γ)
    (hb : 0 < b k) (hr : ∀ l ≤ k, b l ≤ b k)
    (j : ℕ) (hj : k ≤ j) (hg : ∀ n, k ≤ n → n < j → γ*b n ≤ b (n+1)) :
    b k ≤ b j ∧ ∀ l ≤ j, b l ≤ b j := by
  induction j, hj using Nat.le_induction with
  | base => exact ⟨le_rfl,hr⟩
  | succ j hj ih =>
    obtain ⟨hk,hm⟩ := ih (fun n hn h => hg n hn (Nat.lt_succ_of_lt h))
    have hl := (le_mul_of_one_le_left (hb.le.trans hk) hγ.le).trans
      (hg j hj (Nat.lt_succ_self _))
    refine ⟨hk.trans hl,fun l h => ?_⟩
    rcases h.eq_or_lt with rfl|he
    · exact le_rfl
    exact (hm l (Nat.le_of_lt_succ he)).trans hl

theorem propagate {B : ℕ → ℕ → ℝ} {k : ℕ → ℕ} {γ : ℝ} (hγ : 1 < γ)
    (hk : Tendsto k atTop atTop) (hb : Tendsto (fun i => B i (k i)) atTop atTop)
    (hr : ∀ i, ∀ l ≤ k i, B i l ≤ B i (k i))
    (h : ∀ (u v : ℕ → ℕ), StrictMono u → Tendsto v atTop atTop →
      Tendsto (fun i => B (u i) (v i)) atTop atTop →
      (∀ i, ∀ l ≤ v i, B (u i) l ≤ B (u i) (v i)) →
      ∃ i, γ*B (u i) (v i) ≤ B (u i) (v i+1)) :
    ∀ᶠ i in atTop, ∀ j, k i ≤ j → (∀ l ≤ j, B i l ≤ B i j) ∧ γ*B i j ≤ B i (j+1) := by
  classical
  suffices hs : ∀ᶠ i in atTop, ∀ j, k i ≤ j → γ*B i j ≤ B i (j+1) by
    filter_upwards [hs,hb.eventually (eventually_gt_atTop 0)] with i hi hp j hj
    exact ⟨(through_record hγ hp (hr i) j hj fun n hn _ => hi n hn).2,hi j hj⟩
  by_contra hn
  have hf := (not_eventually.mp hn).and_eventually (hb.eventually (eventually_gt_atTop 0))
  obtain ⟨u,hu,hbad⟩ := extraction_of_frequently_atTop hf
  have he (i) : ∃ j, k (u i) ≤ j ∧ ¬γ*B (u i) j ≤ B (u i) (j+1) := by
    by_contra h'
    exact (hbad i).1 fun j hj => not_not.mp fun hg => h' ⟨j,hj,hg⟩
  let v (i) := Nat.find (he i)
  have ht (i) : k (u i) ≤ v i := (Nat.find_spec (he i)).1
  have hp (i) := through_record hγ (hbad i).2 (hr (u i)) (v i) (ht i)
    (fun j hj hj' => not_not.mp (fun hn' => Nat.find_min (he i) hj' ⟨hj,hn'⟩))
  obtain ⟨i,hi⟩ := h u v hu (tendsto_atTop_mono ht (hk.comp hu.tendsto_atTop))
    (tendsto_atTop_mono (fun j => (hp j).1) (hb.comp hu.tendsto_atTop)) (fun j => (hp j).2)
  exact (Nat.find_spec (he i)).2 hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start
end
