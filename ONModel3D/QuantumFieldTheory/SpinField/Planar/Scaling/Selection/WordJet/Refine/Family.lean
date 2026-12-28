module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The common growth budget in a refinement can be computed using
only individual forecasts in the five readings. A single exponent,
four times the requested total degree, suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Step

open Finset PowerSeries
open scoped Classical

variable {u : Step} {k : ℕ} {B K W : ℝ}

/-- The five successive choices are parent, changed initial layer,
parent on the outer ring, child on that ring and child. -/
def stage (u : Step) : Fin 5 → u.Ω → u.I → Direction
  | 0 => u.parent
  | 1 => u.changed
  | 2 => u.outer
  | 3 => u.inner
  | 4 => u.child

def slot (u : Step) (k : ℕ) (x : u.Ω) (i : Option u.I) : ℝ :=
  i.elim 1 fun j => ∑ l : Fin 5, testNorm k 1 (u.stage l x j)

def total (u : Step) (k : ℕ) (x : u.Ω) : ℝ :=
  ∑ i ∈ u.legs.insertNone, u.slot k x i

theorem slot_nonneg (u : Step) (k : ℕ) (x : u.Ω) (i : Option u.I) : 0 ≤ u.slot k x i := by
  cases i with
  | none => exact zero_le_one
  | some i => exact sum_nonneg (s := univ) fun j _ => apply_nonneg (testNorm k 1) (u.stage j x i)

theorem total_one (u : Step) (k : ℕ) (x : u.Ω) : 1 ≤ u.total k x :=
  single_le_sum (f := u.slot k x) (fun i _ => u.slot_nonneg k x i) none_mem_insertNone

theorem total_bound (u : Step) (k : ℕ) (x : u.Ω) (i : u.I) (hi : i ∈ u.legs) (l : Fin 5) :
    ∑ d ∈ range k, |coeff (d+1) (u.stage l x i)| ≤ u.total k x := by
  have ht := positive_sum realNorm (le_refl 1) k (u.stage l x i)
  simp only [realNorm_eq] at ht
  refine ht.trans (le_trans ?_ (single_le_sum (f := u.slot k x)
    (fun j _ => u.slot_nonneg k x j) (some_mem_insertNone.mpr hi)))
  exact single_le_sum (f := fun j => testNorm k 1 (u.stage j x i)) (fun _ _ => apply_nonneg _ _)
    (mem_univ l)

/-- The positive-degree hypotheses never contain products. In the
degree-zero hypothesis an arbitrary already changed subset is allowed
for the current adjacent pair of readings. -/
structure Family (u : Step) (k : ℕ) (B K : ℝ) : Prop where
  nonneg : ∀ x ∈ u.atoms, 0 ≤ u.q x
  mass : ∑ x ∈ u.atoms, u.q x ≤ 1
  base : 1 ≤ B
  one : 1 ≤ K
  individual : ∀ i ∈ u.legs, ∀ l : Fin 5, ∀ d ≤ k,
    ∑ x ∈ u.atoms, u.q x * |coeff d (u.stage l x i)|^(4*k) ≤ K
  subword : ∀ j : Fin 4, ∀ T ⊆ u.legs,
    Subword u.atoms u.q u.legs
      (fun x i => |coeff 0 (mix T (u.stage j.castSucc) (u.stage j.succ) x i)|) B

theorem Family.slot_moment (h : u.Family k B K) (i : Option u.I) (hi : i ∈ u.legs.insertNone) :
    ∑ x ∈ u.atoms, u.q x * (u.slot k x i)^(4*k) ≤
      (5:ℝ)^(4*k+1) * ((k+1:ℝ)^(4*k+1) * K) := by
  cases i with
  | none =>
    simp only [slot, Option.elim, one_pow, mul_one]
    exact h.mass.trans (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))) h.one))
  | some i =>
    have hj := some_mem_insertNone.mp hi
    have he (l : Fin 5) :
        ∑ x ∈ u.atoms, u.q x * testNorm k 1 (u.stage l x i)^(4*k) ≤ (k+1:ℝ)^(4*k+1) * K := by
      have hc := sum_moment h.nonneg nonempty_range_add_one
        (fun x d => |coeff d (u.stage l x i)|) (fun _ _ _ _ => abs_nonneg _)
        (fun d hd => h.individual i hj l d (mem_range_succ_iff.mp hd))
      simpa only [testNorm, radius_eq, realNorm_eq, abs_one, one_pow, mul_one,
        card_range, Nat.cast_add, Nat.cast_one] using hc
    simpa only [slot, Option.elim, card_univ, Fintype.card_fin, Nat.cast_ofNat] using
      sum_moment h.nonneg (univ_nonempty (α := Fin 5))
        (fun x l => testNorm k 1 (u.stage l x i)) (fun _ _ _ _ => apply_nonneg _ _)
        (fun j _ => he j)

theorem Family.moment (h : u.Family k B K) :
    ∑ x ∈ u.atoms, u.q x * (u.total k x)^(4*k) ≤
      ((u.legs.card+1:ℝ) * 5 * (k+1:ℝ))^(4*k+1) * K := by
  have hs := sum_moment h.nonneg insertNone_nonempty (u.slot k)
    (fun x _ i _ => u.slot_nonneg k x i) h.slot_moment
  rw [card_insertNone, Nat.cast_add, Nat.cast_one] at hs
  refine hs.trans_eq ?_
  simp only [mul_pow, mul_assoc]

theorem Family.control (h : u.Family k B K) (hw : 0 ≤ W)
    (hg : ((u.legs.card+1:ℝ) * 5 * (k+1:ℝ))^(4*k+1) * K ≤ W^4) (j : Fin 4)
    (T : Finset u.I) (ht : T ⊆ u.legs) :
    Control u.atoms u.q k u.legs (mix T (u.stage j.castSucc) (u.stage j.succ))
      (u.total k) B W := by
  refine ⟨h.nonneg, h.base, hw, h.subword j T ht, fun x _ => u.total_one _ _, ?_, h.moment.trans hg⟩
  intro x _ i hi
  by_cases hmem : i ∈ T
  · simpa only [mix, ite_eq_left hmem] using u.total_bound k x i hi j.castSucc
  · simpa only [mix, ite_eq_right hmem] using u.total_bound k x i hi j.succ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Step
