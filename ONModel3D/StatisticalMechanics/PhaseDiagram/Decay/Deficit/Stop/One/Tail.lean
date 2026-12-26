module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Process
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Part

/-! Recovery of the terminal rows from their later endpoints, positive/controller.md and
positive/single.md. The calculation applies to a column or to a matrix tested against a vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open Finset Endpoint Ladder
open Walk (Entry)
open Ladder.Insert (Scale)
open scoped Classical

variable {V : Type} [DecidableEq V] {J K m : ℕ} {site : Fin K → V}

/-- All selected rows, including their independent endpoints. -/
def whole (K J : ℕ) (D : Set (Entry V)) : Set (Cell J K V) :=
  {a | Report.table a ∈ D}

/-- The selected rows still alive at time `t`. -/
def rear (K J : ℕ) (D : Set (Entry V)) (t : ℕ) : Set (Cell J K V) :=
  {a | Report.table a ∈ D ∧ t ≤ Report.final a}

/-- The marked weights at a scale. -/
abbrev weight (site : Fin K → V) (m J : ℕ) (Λ : Scale V) (I : Option (Set V)) :
    Cell J K V → ℝ := labelWeight site m Λ.A Λ.L Λ.T Λ.height Λ.v I

theorem sum_final (site : Fin K → V) (m : ℕ) {r t : ℕ} (ht : t ≤ K) (x : Fin r → V) :
    ∑ e : Fin (K+1), (if t ≤ e.val then mass site m x e else 0) = alive site m x t := by
  rw [Fin.sum_univ_eq_sum_range (fun e => if t ≤ e then mass site m x e else 0) (K+1),
    ← sum_filter,← sum_mass x ht]
  refine sum_congr (Finset.ext fun e => ?_) fun _ _ => rfl
  simp only [mem_filter,mem_range,mem_Ico,and_comm]

theorem sum_weight (site : Fin K → V) (m J : ℕ) (Λ : Scale V) (I : Option (Set V))
    (D : Set (Entry V)) (f : Entry V → ℝ) {t : ℕ} (ht : t ≤ K) (r : Fin (J+1)) (x : Fin r → V) :
    (∑ e : Fin (K+1), if (⟨r,x,e⟩ : Cell J K V) ∈ rear K J D t then
        (weight site m J Λ I ⟨r,x,e⟩ * f ⟨r,x⟩)^2 else 0) =
      if (⟨r,x⟩ : Entry V) ∈ D ∧ Marked I x then
        (square Λ.A Λ.L Λ.T Λ.height Λ.v x * (f ⟨r,x⟩)^2) * alive site m x t else 0 := by
  rw [← sum_final site m ht]
  by_cases h : (⟨r,x⟩ : Entry V) ∈ D ∧ Marked I x
  · rw [ite_eq_left h,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    simp only [rear,Set.mem_ofPred_eq,Report.table,Report.final,h.1,true_and,weight,labelWeight,
      ite_eq_left h.2,mul_pow,coef_sq Λ.v_pos]
    split_ifs <;> ring
  · rw [ite_eq_right h]
    refine sum_eq_zero fun e _ => ?_
    simp only [rear,Set.mem_ofPred_eq,Report.table,Report.final,weight,labelWeight]
    by_cases ha : (⟨r,x⟩ : Entry V) ∈ D
    · have hm : ¬ Marked I x := fun h' => h ⟨ha,h'⟩
      simp [ha,hm]
    · simp [ha]

variable [Fintype V]

/-- Restoring all endpoints after `k` costs at most four in the square sum. -/
theorem tail_le (site : Fin K → V) (m J : ℕ) (Λ : Scale V) (I : Option (Set V))
    (D : Set (Entry V)) (f : Entry V → ℝ) {k t : ℕ} (hk : k ≤ K) (ht : t ≤ K)
    (h : ∀ a ∈ D, alive site m a.2 k ≤ 4 * alive site m a.2 t) :
    (∑ a ∈ (univ : Finset (Cell J K V)), if a ∈ rear K J D k then
      (weight site m J Λ I a * f (Report.table a)) ^ 2 else 0) ≤
    4 * ∑ a : Cell J K V, if a ∈ rear K J D t then
      (weight site m J Λ I a * f (Report.table a)) ^ 2 else 0 := by
  rw [Fintype.sum_sigma,Fintype.sum_sigma,mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun x _ => ?_
  change (∑ e : Fin (K+1), if (⟨r,x,e⟩ : Cell J K V) ∈ rear K J D k then
      (weight site m J Λ I ⟨r,x,e⟩ * f ⟨r,x⟩)^2 else 0) ≤
    4 * ∑ e : Fin (K+1), if (⟨r,x,e⟩ : Cell J K V) ∈ rear K J D t then
      (weight site m J Λ I ⟨r,x,e⟩ * f ⟨r,x⟩)^2 else 0
  rw [sum_weight _ _ _ _ _ _ _ hk,sum_weight _ _ _ _ _ _ _ ht]
  split_ifs with hx
  · rw [mul_left_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (h _ hx.1) (mul_nonneg (square_nonneg Λ.v_pos _) (sq_nonneg _))
  · rw [mul_zero]

theorem trim_tail (site : Fin K → V) (m J : ℕ) (Λ : Scale V) (I : Option (Set V))
    (D : Set (Entry V)) (f : Fin K → Report.Record K → Entry V → ℝ) (k : Fin K)
    (ξ : Report.Record K) {t : ℕ} (hkt : k.val < t) (ht : t ≤ K)
    (h : ∀ a ∈ D, alive site m a.2 (k.val+1) ≤ 4 * alive site m a.2 t) :
    (∑ a : Cell J K V, if a ∈ whole K J D then
      (if k.val < a.2.2.val then (weight site m J Λ I a * f k ξ (Report.table a)) ^ 2 else 0)
        else 0) ≤ 4 * ‖Report.trim (rear K J D t)
          (Report.shift Report.final (weight site m J Λ I) Report.table f k ξ)‖ ^ 2 := by
  rw [Report.norm_trim]
  refine le_trans (le_of_eq ?_) ((tail_le site m J Λ I D (f k ξ) k.isLt ht h).trans_eq ?_)
  · refine sum_congr rfl fun a _ => ?_
    simp only [whole,rear,Set.mem_ofPred_eq,Report.final,Nat.succ_le_iff]
    by_cases h : Report.table a ∈ D <;> simp [h]
  · congr 1
    refine sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · change _ = (if k.val < Report.final a then _ else _)^2
      rw [ite_eq_left (hkt.trans_le ha.2)]
    · rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
