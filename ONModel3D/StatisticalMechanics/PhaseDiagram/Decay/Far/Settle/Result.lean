module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle.Family
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle.Size
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Statement

/-! On a still interval the tables with two far legs keep their values, arrival/triple.md (8).
The difference of the Laplace windows is small in the seminorm of every inner source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle

open Finset MeasureTheory
open Duration (Window windowed slot slot_apply)
open Ratio (IsSource wave)
open Ratio.Far (level)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

theorem sum_inner {ρ : ℕ} {c : ℝ} (S : Multiset Window)
    (hS : ∀ f ∈ S, 0 ≤ f ∧ f.support ⊆ box ρ ∧ ∀ x, f x ≤ c) :
    0 ≤ S.sum ∧ S.sum.support ⊆ box ρ ∧ ∀ x, S.sum x ≤ S.card * c := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons f S ih =>
    obtain ⟨h1, h2, h3⟩ := hS f (Multiset.mem_cons_self _ _)
    obtain ⟨g1, g2, g3⟩ := ih fun g hg => hS g (Multiset.mem_cons_of_mem hg)
    rw [Multiset.sum_cons]
    refine ⟨add_nonneg h1 g1, Finsupp.support_add.trans (union_subset h2 g2), fun x => ?_⟩
    rw [Finsupp.add_apply, Multiset.card_cons]
    push_cast
    linarith [h3 x, g3 x]

/-- A sum of inner windows is a bounded multiple of a source. -/
theorem exists_source {q : Window} {m : ℕ} {c : ℝ} (h0 : 0 ≤ q)
    (hs : q.support ⊆ box (2 ^ m / 1000)) (hc : ∀ x, q x ≤ c / 8 ^ m) (hq : q ≠ 0) :
    ∃ (t : ℝ) (p : Window), 0 ≤ t ∧ t ≤ 27 * c ∧ IsSource p (2 ^ m / 1000) ∧ q = t • p := by
  have hc0 : 0 ≤ c / 8 ^ m := (h0 0).trans (hc 0)
  have ht : 0 < q.sum fun _ a => a := by
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hq
    exact sum_pos' (fun y _ => h0 y) ⟨x, hx, lt_of_le_of_ne (h0 x) (Finsupp.mem_support_iff.mp hx).symm⟩
  refine ⟨q.sum fun _ a => a, (q.sum fun _ a => a)⁻¹ • q, ht.le, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · calc (q.sum fun _ a => a) ≤ ∑ _x ∈ box (2 ^ m / 1000), c / 8 ^ m :=
          (sum_le_sum fun x _ => hc x).trans (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => hc0)
      _ = ((2 * (2 ^ m / 1000) + 1 : ℕ) : ℝ) ^ 3 * (c / 8 ^ m) := by
          rw [sum_const, Pressure.box_card, nsmul_eq_mul]; push_cast; ring
      _ ≤ (3 * 2 ^ m) ^ 3 * (c / 8 ^ m) := by
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 3) hc0
          have h1 : 2 ^ m / 1000 ≤ 2 ^ m := Nat.div_le_self _ _
          have h2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          have h3 : 2 * (2 ^ m / 1000) + 1 ≤ 3 * 2 ^ m := by omega
          exact_mod_cast h3
      _ = 27 * c := by
          rw [show (8:ℝ) = 2 ^ 3 by norm_num, mul_pow, ← pow_mul, ← pow_mul, mul_comm 3 m]
          field_simp; ring
  · exact fun x => mul_nonneg (inv_nonneg.mpr ht.le) (h0 x)
  · rw [Finsupp.sum_smul_index' fun _ => rfl]
    simp only [smul_eq_mul]
    rw [← Finsupp.mul_sum, inv_mul_cancel₀ ht.ne']
  · exact Finsupp.support_smul.trans hs
  · rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

/-- A bound for all sources is a bound for the sums of inner windows. -/
theorem level_sum {q : Window} {m : ℕ} {c T X : ℝ} (h0 : 0 ≤ q)
    (hs : q.support ⊆ box (2 ^ m / 1000)) (hc : ∀ x, q x ≤ c / 8 ^ m) (hT : 27 * c ≤ T)
    {f : Window} (hf : ∀ p, IsSource p (2 ^ m / 1000) → level i j ν p f ≤ X ^ 2) :
    level i j ν q f ≤ (T * X) ^ 2 := by
  by_cases hq : q = 0
  · have h1 := level_source (i := i) (j := j) (ν := ν) 0 f 0
    rw [smul_zero] at h1
    rw [hq, h1]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity
  · obtain ⟨t, p, ht, htc, hp, rfl⟩ := exists_source h0 hs hc hq
    rw [level_source, mul_pow]
    exact (mul_le_mul_of_nonneg_left (hf p hp) (sq_nonneg t)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht (htc.trans hT) 2) (sq_nonneg X))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle

namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open MeasureTheory
open Duration (Window windowed slot slot_apply)
open Ratio (IsSource wave)
open Ratio.Far (level)
open Settle

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- The tables with two far legs are almost constant on a still interval, from its start. -/
theorem settle_start (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (k : ℕ) (H : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ κ : ℝ, 0 < κ ∧ ∀ m n : ℕ, m ≤ n → Combine.Still i j ν κ m n →
      ∀ P Q : Multiset Window, P.card = k + 2 → Q.card = k →
        (∀ f ∈ P + Q, 0 ≤ f ∧ f.support ⊆ box (2 ^ m / 1000) ∧ ∀ x, f x ≤ H / 8 ^ m) →
          |windowed i j ν P (Q + {wave n, wave n}) - windowed i j ν P (Q + {wave m, wave m})| ≤
            ε / 2 ^ (m * k) := by
  obtain ⟨B, hB, hw⟩ := level_wave h hij
  let T : ℝ := 27 * ((k + 2 : ℕ) * |H|) + 1
  let A : ℝ := T * (1500000 * |H|) + 1
  let L : ℝ := 2 * (2 ^ (k + 2) * cost (k + 2)) * (T * (T * B)) * A ^ k
  have hT : 0 < T := by positivity
  have hA : 0 < A := by positivity
  have hL : 0 < L := by have := cost_pos (k + 2); positivity
  refine ⟨(ε / L) ^ 2, by positivity, fun m n hn hstill P Q hP hQ hin => ?_⟩
  have hin' (f : Window) (hf : f ∈ P + Q) :
      0 ≤ f ∧ f.support ⊆ box (2 ^ m / 1000) ∧ ∀ x, f x ≤ |H| / 8 ^ m := by
    obtain ⟨h1, h2, h3⟩ := hin f hf
    exact ⟨h1, h2, fun x => (h3 x).trans (div_le_div_of_nonneg_right (le_abs_self H) (by positivity))⟩
  let D : Window := wave n - wave m
  -- the size of every leg against a partial sum of the positive legs
  have size {f : Window} {X : ℝ} (hf : ∀ p, IsSource p (2 ^ m / 1000) → level i j ν p f ≤ X ^ 2)
      (S : Multiset Window) (hS : S ≤ P) : level i j ν S.sum f ≤ (T * X) ^ 2 := by
    obtain ⟨h1, h2, h3⟩ := sum_inner (c := |H| / 8 ^ m) S fun f hf =>
      hin' f (Multiset.mem_add.mpr (.inl (Multiset.mem_of_le hS hf)))
    refine level_sum (c := (k + 2 : ℕ) * |H|) h1 h2 (fun x => (h3 x).trans ?_)
      (by simp only [T]; linarith) hf
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (Multiset.card_le_card hS).trans_eq hP
  have mono {p : Window} (hp : IsSource p (2 ^ m / 1000)) : IsSource p (2 ^ n / 1000) :=
    hp.mono (Nat.div_le_div_right (Nat.pow_le_pow_right two_pos hn))
  have key (w : Window) (hw' : ∀ p, IsSource p (2 ^ m / 1000) → level i j ν p w ≤ B ^ 2) :
      |windowed i j ν P (D ::ₘ w ::ₘ Q)| ≤ ε / 2 ^ (m * k) / 2 := by
    let M : Multiset (Window × ℝ) :=
      (D, T * (ε / L)) ::ₘ (w, T * B) ::ₘ Q.map fun f => (f, A / 2 ^ m)
    have h1 := table_bound h hij (P := P) (M := M) hP (by simp [M, hQ])
      (fun f hf => (hin' f (Multiset.mem_add.mpr (.inl hf))).1)
      (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact mul_pos hT (div_pos hε hL)
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact mul_pos hT hB
        · obtain ⟨f, _, rfl⟩ := Multiset.mem_map.mp hx
          exact div_pos hA (by positivity))
      (fun S hS x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact size (fun p hp => hstill n hn le_rfl p hp) S hS
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact size hw' S hS
        · obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.mp hx
          obtain ⟨g1, g2, g3⟩ := hin' f (Multiset.mem_add.mpr (.inr hf))
          refine (size (fun p hp => level_inner h hij hp g1 g2 g3) S hS).trans ?_
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by simp only [A]; linarith) (by positivity))
    have e1 : M.map Prod.fst = D ::ₘ w ::ₘ Q := by simp [M]
    have e2 : (M.map Prod.snd).prod = T * (ε / L) * (T * B * (A / 2 ^ m) ^ k) := by
      simp [M, hQ]
    rw [e1, e2] at h1
    refine h1.trans (le_of_eq ?_)
    have hc := cost_pos (k + 2)
    rw [div_pow, ← pow_mul]
    simp only [L]
    field_simp
  have e (w : Window) : Q + {w, w} = w ::ₘ w ::ₘ Q := by
    rw [add_comm, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
  have split : windowed i j ν P (Q + {wave n, wave n}) - windowed i j ν P (Q + {wave m, wave m}) =
      windowed i j ν P (D ::ₘ wave n ::ₘ Q) + windowed i j ν P (D ::ₘ wave m ::ₘ Q) := by
    have h1 := (slot i j ν P (wave n ::ₘ Q)).map_sub (wave n) (wave m)
    have h2 := (slot i j ν P (wave m ::ₘ Q)).map_sub (wave n) (wave m)
    simp only [slot_apply] at h1 h2
    rw [Multiset.cons_swap (wave m) (wave n)] at h1
    rw [e, e, h1, h2]
    ring
  rw [split]
  have h1 := key (wave n) fun p hp => hw p n (mono hp)
  have h2 := key (wave m) fun p hp => hw p m hp
  refine (abs_add_le _ _).trans ?_
  linarith

theorem settle (h : Threshold.BoundaryState β ν) (hij : i ≠ j) : Settle i j ν := by
  intro k H ε hε
  obtain ⟨κ, hκ, hs⟩ := settle_start h hij k H hε
  exact ⟨κ, hκ, 0, 0, fun m _ n hn => hs m n hn⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
