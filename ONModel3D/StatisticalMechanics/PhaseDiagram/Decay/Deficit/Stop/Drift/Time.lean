module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Remainder
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Label
import Mathlib.Tactic.Linarith

/-! A common deterministic division for the low static matrices in positive/pinch.md (6).
At coarse scales cut the faces into dyadic intervals. At finer scales subdivide the phases of
each face. When the requested number of intervals exceeds the number of phases, the quadratic
allowance for the number of cuts already permits separating every step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut

open Finset

variable {K m R M : ℕ} {V : Type}

/-- Faces are visited in order, and phases are visited in order within each face. -/
structure Ordered (step : V × Fin m ≃ Fin K) (H : V → Fin (R+1)) : Prop where
  face : ∀ i j : Fin K, i ≤ j → H (step.symm i).1 ≤ H (step.symm j).1
  phase : ∀ i j : Fin K, i ≤ j → H (step.symm i).1 = H (step.symm j).1 →
    (step.symm i).2 ≤ (step.symm j).2

/-- The dyadic cell of a face at level `k`. -/
def faceCell (H : V → Fin (R+1)) (k : ℕ) (x : V) : Fin (2^k) :=
  ⟨Insert.dyadic R k (H x).val,Insert.dyadic_lt (Nat.le_of_lt_succ (H x).isLt)⟩

theorem faceCell_mono (H : V → Fin (R+1)) (k : ℕ) {x y : V} (h : H x ≤ H y) :
    faceCell H k x ≤ faceCell H k y :=
  Fin.mk_le_mk.mpr (Nat.div_le_div_right (Nat.mul_le_mul_right _ h))

/-- Two bounded indices and one extra value for times after the last report. -/
abbrev count (M : ℕ) : ℕ := (M+1)*(M+1)+1

theorem count_le (hM : 0 < M) : (count M : ℝ) ≤ 5 * (M:ℝ)^2 := by
  have h : (1:ℝ) ≤ M := by exact_mod_cast hM
  rw [count]
  push_cast
  nlinarith

/-- At most `M+1` cells of faces and at most `M+1` cells of phases. -/
def code (f : Fin K → Fin (M+1) × Fin (M+1)) (j : ℕ) : Fin (count M) :=
  if h : j < K then (finProdFinEquiv (f ⟨j,h⟩)).castSucc else Fin.last _

theorem code_eq (f : Fin K → Fin (M+1) × Fin (M+1)) (i j : Fin K) :
    code f i.val = code f j.val ↔ f i = f j := by
  rw [code, code, dite_eq_left i.isLt, dite_eq_left j.isLt, Fin.castSucc_inj, EmbeddingLike.apply_eq_iff_eq]

theorem code_fibered (f : Fin K → Fin (M+1) × Fin (M+1))
    (h : ∀ i j k : Fin K, i ≤ j → j ≤ k → f i = f k → f j = f i) : Row.Fibered (code f) := by
  intro i j k hij hjk h1
  by_cases hk : k < K
  · have hi := hij.trans_lt (hjk.trans_lt hk)
    have hj := hjk.trans_lt hk
    exact (code_eq f ⟨j,hj⟩ ⟨i,hi⟩).mpr (h ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ hij hjk
      ((code_eq f ⟨i,hi⟩ ⟨k,hk⟩).mp h1))
  · by_cases hi : i < K
    · rw [code, code, dite_eq_left hi, dite_eq_right hk] at h1
      exact absurd h1 (Fin.castSucc_ne_last _)
    · have hj : ¬ j < K := by omega
      rw [code, code, dite_eq_right hj, dite_eq_right hi]

theorem cell_count (M : ℕ) : 2^Nat.log 2 M ≤ M+1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  exact (Nat.pow_log_le_self 2 hM.ne').trans (Nat.le_succ _)

/-- The division used for the fixed schedules. -/
def divide (step : V × Fin m ≃ Fin K) (H : V → Fin (R+1)) (M : ℕ) : ℕ → Fin (count M) :=
  if h : M ≤ R+1 then
    code (M := M) fun j : Fin K =>
      (Fin.castLE (cell_count M) (faceCell H (Nat.log 2 M) (step.symm j).1),0)
  else if M ≤ m then
    code (M := M) fun j : Fin K =>
      (Fin.castLE (by omega) (H (step.symm j).1), equal m M (step.symm j).2)
  else fun j => ⟨min j ((M+1)*(M+1)),Nat.lt_succ_of_le (min_le_right _ _)⟩

variable {step : V × Fin m ≃ Fin K} {H : V → Fin (R+1)}

theorem divide_fibered (h : Ordered step H) (M : ℕ) : Row.Fibered (divide step H M) := by
  rw [divide]
  split_ifs with hR hm
  · refine code_fibered _ fun i j k hij hjk hik => ?_
    have h1 := Fin.castLE_injective (cell_count M) (Prod.mk.inj hik).1
    have h2 := faceCell_mono H (Nat.log 2 M) (h.face i j hij)
    have h3 := faceCell_mono H (Nat.log 2 M) (h.face j k hjk)
    rw [le_antisymm (h3.trans h1.ge) h2]
  · refine code_fibered _ fun i j k hij hjk hik => ?_
    have h1 : H (step.symm i).1 = H (step.symm k).1 := Fin.castLE_injective (show R+1 ≤ M+1 by omega) (Prod.mk.inj hik).1
    have h2 := le_antisymm (h.face i j hij) ((h.face j k hjk).trans h1.ge)
    rw [h2.symm]
    refine Prod.ext rfl ?_
    exact equal_fibered m M _ _ _ (h.phase i j hij h2) (h.phase j k hjk (h2.symm.trans h1))
      (Prod.mk.inj hik).2
  · intro i j k hij hjk hik
    have h1 := congrArg Fin.val hik
    apply Fin.ext
    dsimp only at h1 ⊢
    omega

theorem divide_coarse (h : M ≤ R+1) {i j : Fin K} (h1 : divide step H M i.val = divide step H M j.val) :
    faceCell H (Nat.log 2 M) (step.symm i).1 = faceCell H (Nat.log 2 M) (step.symm j).1 := by
  rw [divide, dite_eq_left h, code_eq] at h1
  exact Fin.castLE_injective (cell_count M) (Prod.mk.inj h1).1

theorem divide_fine (h : ¬ M ≤ R+1) (hm : M ≤ m) {i j : Fin K}
    (h1 : divide step H M i.val = divide step H M j.val) :
    (H (step.symm i).1, equal m M (step.symm i).2) =
      (H (step.symm j).1, equal m M (step.symm j).2) := by
  rw [divide, dite_eq_right h, ite_eq_left hm, code_eq] at h1
  exact Prod.ext (Fin.castLE_injective (show R+1 ≤ M+1 by omega) (Prod.mk.inj h1).1) (Prod.mk.inj h1).2

theorem divide_empty (h : ¬ M ≤ R+1) (hm : ¬ M ≤ m) (hK : K ≤ m^2) (b : Fin (count M)) :
    part K (divide step H M) b = ∅ := by
  ext i
  simp only [mem_part, notMem_empty, iff_false]
  rintro ⟨hi,_,h1⟩
  have h2 : divide step H M (i+1) = divide step H M i := not_not.mp h1
  rw [divide, dite_eq_right h, ite_eq_right hm] at h2
  have h4 := congrArg Fin.val h2
  dsimp only at h4
  have h3 : m^2 ≤ (M+1)*(M+1) := by rw [sq]; gcongr <;> omega
  omega

theorem phase_count (hM : 0 < M) (hm : M ≤ m) (b : Fin (M+1)) :
    (#{u : Fin m | equal m M u.val = b} : ℝ) ≤ 2*m/M := by
  let J := univ.filter (fun u : Fin m => equal m M u.val = b)
  rcases J.eq_empty_or_nonempty with h | h
  · change (#J : ℝ) ≤ _
    rw [h, card_empty, Nat.cast_zero]; positivity
  let i := J.min' h
  let j := J.max' h
  have hi : equal m M i.val = b := (mem_filter.mp (J.min'_mem h)).2
  have hj : equal m M j.val = b := (mem_filter.mp (J.max'_mem h)).2
  have h1 := equal_close hM (show i.val ≤ j.val from J.min'_le_max' h) j.isLt.le (hi.trans hj.symm)
  have h2 : #J ≤ #(Ico i.val (j.val+1)) := card_le_card_of_injOn Fin.val
    (fun u hu => mem_Ico.mpr ⟨J.min'_le u hu,Nat.lt_succ_of_le (J.le_max' u hu)⟩)
    Fin.val_injective.injOn
  rw [Nat.card_Ico] at h2
  have h3 : (#J : ℝ) ≤ ((j.val - i.val : ℕ) : ℝ) + 1 := by exact_mod_cast (show #J ≤ j.val-i.val+1 by omega)
  have h4 : (1:ℝ) ≤ m/M := (one_le_div (by exact_mod_cast hM)).mpr (by exact_mod_cast hm)
  change (#J : ℝ) ≤ _
  rw [mul_div_assoc]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut
end
