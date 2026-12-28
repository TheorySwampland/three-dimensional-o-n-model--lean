module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Close
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On one path exclude both fixed terminal positions before sampling
well-separated marks. A heavy ball is absorbed into the same child
penalty as for one terminal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

section

open NonGaussian NearLeg
open NonGaussian.Encounter (cube child_cube_subset)
open NonGaussian.Relative (away away_pos penalty cell ball_le)
open Finset
open scoped Classical

section

variable {B : Finset Site} {l m L : ℕ} {f : Site → ℝ} {o : Site}

theorem clear_light (hm : 0 < m) (hf : ∀ x ∈ B, 0 ≤ f x) (a b : Site)
    (h : ∀ x : Site, 4*m * ballMass B l f x ≤ ∑ x ∈ B, f x) :
    (∑ x ∈ B, f x)^m ≤ 4^m * tuples B m l (away l a (away l b f)) := by
  let F := away l a (away l b f)
  have h₀ (x) : 0 ≤ ballMass B l f x := by
    refine sum_nonneg fun y hy => ?_
    split
    · exact hf _ hy
    exact le_rfl
  have h₁ : (∑ x ∈ B, f x) ≤ (∑ x ∈ B, F x) + ballMass B l f a + ballMass B l f b := by
    rw [ballMass,ballMass,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    by_cases ha : (l:ℝ) ≤ dist x a
    · by_cases hb : (l:ℝ) ≤ dist x b
      · simp [F,away,ha,hb,not_lt.mpr ha,not_lt.mpr hb]
      simp [F,away,ha,hb,not_le.mp hb,not_lt.mpr ha]
    unfold F away
    rw [ite_eq_right ha,ite_eq_left (not_le.mp ha),zero_add]
    exact le_add_of_nonneg_right (by split;exact hf _ hx;exact le_rfl)
  have h₂ (x : Site) : 4 * ballMass B l f x ≤ ∑ y ∈ B, f y := by
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith only [h x,mul_le_mul_of_nonneg_right hm' (h₀ x)]
  have h₃ : (∑ x ∈ B, f x) ≤ 2 * ∑ x ∈ B, F x := by
    linarith only [h₁,h₂ a,h₂ b]
  have hh : ∀ x ∈ B, (m:ℝ) * ballMass B l F x ≤ (∑ y ∈ B, F y)/2 := by
    intro x _
    have ha : ballMass B l F x ≤ ballMass B l f x := by
      refine sum_le_sum fun y hy => ?_
      split
      · unfold F away
        split_ifs <;> first | exact le_rfl | exact hf _ hy
      exact le_rfl
    linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) m),h x,h₃]
  refine (pow_le_pow_left₀ (sum_nonneg hf) h₃ m).trans ?_
  rw [mul_pow,show (4:ℝ) = 2*2 by norm_num,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (many_tuples (away_pos l a (away_pos l b hf)) hh) (by positivity)

theorem prune (hL : 1 ≤ L) (hl : 1 ≤ l) (hm : 0 < m)
    (hf : ∀ x ∈ cube o (L*(2*l)), 0 ≤ f x) (a b : Site) :
    (∑ x ∈ cube o (L*(2*l)), f x)^m ≤
      penalty m * (∑ i : Fin 3 → Fin L, (∑ x ∈ cell o (2*l) i, f x)^m) +
      4^m * tuples (cube o (L*(2*l))) m l (away l a (away l b f)) := by
  let F := fun i : Fin 3 → Fin L => ∑ x ∈ cell o (2*l) i, f x
  have hp (i) : 0 ≤ F i := sum_nonneg fun x hx => hf x (child_cube_subset _ _ _ hx)
  by_cases hb : ∀ y, 4*m*ballMass (cube o (L*(2*l))) l f y ≤ ∑ x ∈ cube o (L*(2*l)), f x
  · exact (clear_light hm hf a b hb).trans (le_add_of_nonneg_left
      (mul_nonneg (by unfold penalty; positivity)
        (sum_nonneg fun i _ => pow_nonneg (hp i) _)))
  push Not at hb
  obtain ⟨y,hy⟩ := hb
  obtain ⟨i,hi,hh⟩ := exists_max_image univ F ⟨fun _ => ⟨0,hL⟩,mem_univ _⟩
  have hu := ball_le (hp i) hl hf (fun j => hh j (mem_univ _)) y
  have hv : (∑ x ∈ cube o (L*(2*l)), f x) ≤ 108*m*F i := by
    linarith only [hy,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) m)]
  have hs := pow_le_pow_left₀ (sum_nonneg hf) hv m
  rw [mul_pow] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => F j ^ m)
    (fun j _ => pow_nonneg (hp j) _) hi) (by positivity)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity)
        (tuples_nonneg (away_pos l a (away_pos l b hf)) m l))))

end

variable {m l L : ℕ} {o : Site}
variable {I : Type} (q : I → ℝ) (D B : Finset Site) (P : Site → I)

def inside (r : I → ℝ) (x : Site) :=
  if x ∈ D then q (P x) - r (P x) else 0

theorem inside_sum (r : I → ℝ) :
    (∑ x ∈ B, inside q D P r x) = clock q (B∩D) P r := by
  simp only [inside,clock,← filter_mem_eq_inter,sum_filter]

def valid (l : ℕ) (a b : Site) (x : Fin m → Site) :=
  (∀ i, x i ∈ B) ∧ Pairwise (fun i j => (l:ℝ) ≤ dist (x i) (x j)) ∧
    (∀ i, (l:ℝ) ≤ dist (x i) a) ∧ (∀ i, (l:ℝ) ≤ dist (x i) b)

def sample (l : ℕ) (a b : Site) (x : Fin m → ↥D) (r : I → ℝ) :=
  if valid B l a b (fun i => x i) then
    marks q (List.ofFn (fun i => P (x i))) r else 0

theorem sample_continuous (l : ℕ) (a b : Site) (x : Fin m → ↥D) :
    Continuous (sample q D B P l a b x) := by
  unfold sample
  split
  · exact continuous_marks ..
  exact continuous_const

theorem replace_domain (m : ℕ) (F : (Fin m → Site) → ℝ) :
    (∑ x : Fin m → ↥B, if ∀ i, (x i).val ∈ D then F (fun i => x i) else 0) =
    (∑ x : Fin m → ↥D, if ∀ i, (x i).val ∈ B then F (fun i => x i) else 0) := by
  rw [← sum_filter,← sum_filter]
  refine sum_bij' (fun x hx i => ⟨x i,(mem_filter.mp hx).2 i⟩)
    (fun x hx i => ⟨x i,(mem_filter.mp hx).2 i⟩) ?_ ?_ ?_ ?_ ?_
  · exact fun x _ => mem_filter.mpr ⟨mem_univ _,fun i => (x i).property⟩
  · exact fun x _ => mem_filter.mpr ⟨mem_univ _,fun i => (x i).property⟩
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  exact fun _ _ => rfl

theorem tuples_inside (m l : ℕ) (a b : Site) (r : I → ℝ) :
    tuples B m l (away l a (away l b (inside q D P r))) =
      ∑ x : Fin m → ↥D, sample q D B P l a b x r := by
  let F (x : Fin m → Site) :=
    if Pairwise (fun i j => (l:ℝ) ≤ dist (x i) (x j)) ∧
      (∀ i, (l:ℝ) ≤ dist (x i) a) ∧ (∀ i, (l:ℝ) ≤ dist (x i) b)
    then marks q (List.ofFn (fun i => P (x i))) r else 0
  refine Eq.trans ?_ ((replace_domain D B m F).trans ?_)
  · refine sum_congr rfl fun x _ => ?_
    by_cases hs : separated l x
    · rw [ite_eq_left hs]
      by_cases hd : ∀ i, (x i).val ∈ D
      · rw [ite_eq_left hd]
        by_cases ha : ∀ i, (l:ℝ) ≤ dist (x i).val a
        · by_cases hb : ∀ i, (l:ℝ) ≤ dist (x i).val b
          · unfold separated at hs
            simp [F,hs,ha,hb,away,inside,hd,marks,List.prod_ofFn]
          have hn := hb
          push Not at hn
          obtain ⟨i,hi⟩ := hn
          simp only [F,hb,and_false,ite_false]
          exact prod_eq_zero (mem_univ i) (by simp [away,ha,hi])
        have hn := ha
        push Not at hn
        obtain ⟨i,hi⟩ := hn
        simp only [F,ha,false_and,and_false,ite_false]
        exact prod_eq_zero (mem_univ i) (by simp [away,hi])
      rw [ite_eq_right hd]
      push Not at hd
      obtain ⟨i,hi⟩ := hd
      exact prod_eq_zero (mem_univ i) (by simp [away,inside,hi])
    rw [ite_eq_right hs]
    unfold separated at hs
    simp only [F,hs,false_and,ite_false,ite_self]
  refine sum_congr rfl fun x _ => ?_
  by_cases hs : ∀ i, (x i).val ∈ B
  · simp [F,sample,valid,hs]
  simp only [F,sample,valid,hs,ite_false,false_and]

theorem prune_clock (hL : 1 ≤ L) (hl : 1 ≤ l) (hm : 0 < m)
    (a b : Site) (r : I → ℝ) (hr : r ≤ q) :
    (clock q (cube o (L*(2*l))∩D) P r)^m ≤
      penalty m * (∑ i : Fin 3 → Fin L, (clock q (cell o (2*l) i∩D) P r)^m) +
      4^m * ∑ x : Fin m → ↥D, sample q D (cube o (L*(2*l))) P l a b x r := by
  have hf : ∀ x ∈ cube o (L*(2*l)), 0 ≤ inside q D P r x := by
    intro x _
    unfold inside
    split
    · exact sub_nonneg.mpr (hr _)
    exact le_rfl
  simpa only [inside_sum,tuples_inside] using prune hL hl hm hf a b

end

section
open NonGaussian NonGaussian.Bridge Chain Finset
open NonGaussian.Encounter (cube)
open NonGaussian.Relative (penalty cell)

variable {I E : Type} (q : I → ℝ) (D B : Finset Site) (P : Site → I)

def moment (m : ℕ) (r : I → ℝ) := (clock q (B∩D) P r)^m

theorem moment_continuous (m : ℕ) : Continuous (moment q D B P m) :=
  (continuous_clock ..).pow m

variable [Fintype I] [Fintype E] [DecidableEq I] (G : NonGaussian.Bridge.Graph I E)
    (y v : I) {q} {m l L : ℕ} {o : Site} {w : ℝ}

def chargeOne (q : I → ℝ) (a b : Site) (m l : ℕ) :=
  ∑ x : Fin m → ↥D, attach G q y v (P a) (P b) (sample q D B P l a b x)

def chargeBoth (q : I → ℝ) (m l : ℕ) :=
  ∑ a ∈ D, ∑ b ∈ D, (chargeOne D B P G y v q a b m l + chargeOne D B P G v y q a b m l)

def chargeBridge (q : I → ℝ) (t : Site) (m l : ℕ) :=
  ∑ x : Fin m → ↥D, see G q y v (sample q D B P l t t x)

def charges (q : I → ℝ) (t : Site) (m l : ℕ) (w : ℝ) :=
  chargeBridge D B P G y v q t m l + w * chargeBoth D B P G y v q m l

def power (q : I → ℝ) (m : ℕ) (w : ℝ) :=
  expense G q D P y v w (moment q D B P m)

variable (o : Site)

def branch (q : I → ℝ) (m l L : ℕ) (r : I → ℝ) :=
  penalty m * ∑ i : Fin 3 → Fin L, moment q D (cell o (2*l) i) P m r

omit [Fintype I] [DecidableEq I] in
theorem branch_continuous (q : I → ℝ) (m l L : ℕ) :
    Continuous (branch D P o q m l L) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => moment_continuous ..)

theorem step_one (hq : 0 ≤ q) (hL : 1 ≤ L) (hl : 1 ≤ l) (hm : 0 < m) (a b : Site) :
    attach G q y v (P a) (P b) (moment q D (cube o (L*(2*l))) P m) ≤
      attach G q y v (P a) (P b) (branch D P o q m l L) +
      4^m * chargeOne D (cube o (L*(2*l))) P G y v q a b m l := by
  let F := sample (m := m) q D (cube o (L*(2*l))) P l a b
  have hf (x) : Continuous (F x) := sample_continuous ..
  have hs : Continuous (fun r => ∑ x, F x r) := continuous_finsetSum _ fun x _ => hf x
  have hh : Continuous (fun r => (4:ℝ)^m * ∑ x, F x r) := continuous_const.mul hs
  have he := attach_mono G y v (P a) (P b) hq
    (moment_continuous q D (cube o (L*(2*l))) P m)
    ((branch_continuous D P o q m l L).add hh)
    (fun r _ hr => prune_clock q D P hL hl hm a b r hr)
  change _ ≤ attach G q y v (P a) (P b)
    (fun r => branch D P o q m l L r + 4^m * ∑ x, F x r) at he
  rw [attach_add G _ _ _ _ hq (branch_continuous ..) hh,attach_scale,
    attach_sum G _ _ _ _ hq univ hf] at he
  exact he

theorem step_bridge (hq : 0 ≤ q) (hL : 1 ≤ L) (hl : 1 ≤ l) (hm : 0 < m) :
    see G q y v (moment q D (cube o (L*(2*l))) P m) ≤
      see G q y v (branch D P o q m l L) +
      4^m * chargeBridge D (cube o (L*(2*l))) P G y v q o m l := by
  let F := sample (m := m) q D (cube o (L*(2*l))) P l o o
  have hf (x) : Continuous (F x) := sample_continuous ..
  have hs : Continuous (fun r => ∑ x, F x r) := continuous_finsetSum _ fun x _ => hf x
  have hh : Continuous (fun r => (4:ℝ)^m * ∑ x, F x r) := continuous_const.mul hs
  have he := see_mono G hq y v (moment_continuous q D (cube o (L*(2*l))) P m)
    ((branch_continuous D P o q m l L).add hh)
    (fun r _ hr => prune_clock q D P hL hl hm o o r hr)
  change _ ≤ see G q y v (fun r => branch D P o q m l L r + 4^m * ∑ x, F x r) at he
  rw [see_add G _ _ hq (branch_continuous ..) hh,see_mul,
    see_sum G hq _ _ univ hf] at he
  exact he

theorem step_pair (hq : 0 ≤ q) (hL : 1 ≤ L) (hl : 1 ≤ l) (hm : 0 < m) :
    coupled G q D P y v (moment q D (cube o (L*(2*l))) P m) ≤
      coupled G q D P y v (branch D P o q m l L) +
      4^m * chargeBoth D (cube o (L*(2*l))) P G y v q m l := by
  simp only [chargeBoth,coupled,mul_sum,← sum_add_distrib,mul_add]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  exact (add_le_add (step_one D P G y v o hq hL hl hm a b)
    (step_one D P G v y o hq hL hl hm a b)).trans_eq (add_add_add_comm ..)

theorem expense_branch (hq : 0 ≤ q) (m l L : ℕ) (w : ℝ) :
    expense G q D P y v w (branch D P o q m l L) =
      penalty m * ∑ i : Fin 3 → Fin L, power D (cell o (2*l) i) P G y v q m w := by
  let F := fun i : Fin 3 → Fin L => moment q D (cell o (2*l) i) P m
  have hf (i) : Continuous (F i) := moment_continuous ..
  unfold branch expense
  rw [see_mul,coupled_scale,see_sum G hq _ _ univ hf,coupled_sum G _ _ _ _ hq univ hf]
  simp only [power,expense,sum_add_distrib,← mul_sum,F]
  ring

theorem step (hq : 0 ≤ q) (hw : 0 ≤ w) (hL : 1 ≤ L) (hl : 1 ≤ l) (hm : 0 < m) :
    power D (cube o (L*(2*l))) P G y v q m w ≤
      penalty m * (∑ i : Fin 3 → Fin L, power D (cell o (2*l) i) P G y v q m w) +
      4^m * charges D (cube o (L*(2*l))) P G y v q o m l w := by
  rw [← expense_branch D P G y v o hq]
  refine (add_le_add (step_bridge D P G y v o hq hL hl hm)
    (mul_le_mul_of_nonneg_left (step_pair D P G y v o hq hL hl hm) hw)).trans_eq ?_
  unfold expense charges
  ring

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
