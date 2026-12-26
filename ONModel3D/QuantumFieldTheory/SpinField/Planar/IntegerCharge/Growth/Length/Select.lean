module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length.Rare
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Profile
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Analysis.SpecificLimits.Basic

/-! Impose each finite list of deficit tests only beyond the prefix
chosen for that list. All exclusions within an earlier prefix are then
covered by the tests at that prefix, including its last index. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length

open History Filter NonGaussian
open NonGaussian.Long.Profile (Selected Scope deficitAt)

variable {ν : State} {a : ℕ → ℕ} {η : ℝ}

private theorem finite_tests (E : ℕ → Set ℕ) (he : ∀ j, Rare a (E j)) (m : ℕ) :
    Rare a {v | ∃ j ≤ m, v ∈ E j} := by
  induction m with
  | zero => simpa using he 0
  | succ m ih =>
    refine (ih.union (he (m+1))).mono ?_
    rintro v ⟨j,hj,hv⟩
    rcases hj.eq_or_lt with rfl | hj
    · exact Or.inr hv
    exact Or.inl ⟨j,Nat.le_of_lt_succ hj,hv⟩

theorem diagonal (ha : Tendsto a atTop atTop) {E : ℕ → Set ℕ}
    (hm : Monotone E) (he : ∀ m, Rare a (E m)) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ Rare (a ∘ b) {v | ∃ m, a (b m) < v ∧ v ∈ E m} := by
  classical
  obtain ⟨u,hu,hau⟩ := strictMono_subseq_of_tendsto_atTop ha
  obtain ⟨w,hw,hcount⟩ := extraction_forall_of_eventually fun m =>
    ((he m).comp hu) (1 / ((m:ℝ)+1)) (by positivity)
  let b := u ∘ w
  have hb : StrictMono (a ∘ b) := hau.comp hw
  refine ⟨b,hu.comp hw,fun ε hε => ?_⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hε] with n hn
  refine le_trans ?_ ((hcount n).trans (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)))
  refine Nat.cast_le.mpr (Finset.card_le_card fun v hv => ?_)
  obtain ⟨hi,m,hv',ht⟩ := Finset.mem_filter.mp hv
  have hmn : m < n := hb.lt_iff_lt.mp (hv'.trans_le
    (Nat.le_of_lt_succ (Finset.mem_Ico.mp hi).2))
  exact Finset.mem_filter.mpr ⟨hi,hm hmn.le ht⟩

theorem select (hν : IsFreeBoundaryState betaChi ν) (ha : Prefix ν a) (hw : Poor ν a)
    (hη : 0 < η) (hη' : η < 1/8) :
    ∃ (P : ℕ → Prop) (b : ℕ → ℕ), StrictMono b ∧ Skips ν η (a ∘ b) P ∧ Scope ν η P := by
  let E (m : ℕ) := {v | ∃ j ≤ m, ∃ k ≤ m, Selected ν η v ∧
    1 / ((m:ℝ) + 1) ≤ deficitAt ν (k+1) (v+j)}
  have hm : Monotone E := by
    rintro m n h v ⟨j,hj,k,hk,hs,hv⟩
    exact ⟨j,hj.trans h,k,hk.trans h,hs,
      (one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr h) _)).trans hv⟩
  have he (m : ℕ) : Rare a (E m) :=
    finite_tests _ (fun j => finite_tests _ (fun k =>
      hw η hη hη' j (k+1) (Nat.succ_pos _) (1 / ((m:ℝ)+1)) (by positivity)) m) m
  obtain ⟨b,hb,hrare⟩ := diagonal ha.grows hm he
  let Q (v : ℕ) := Selected ν η v ∧ ¬ ∃ m, a (b m) < v ∧ v ∈ E m
  have hq : Skips ν η (a ∘ b) Q := by
    refine hrare.mono ?_
    rintro v ⟨hs,hn⟩
    exact Classical.byContradiction fun h => hn ⟨hs,h⟩
  let P (v : ℕ) := Q v ∧ Slow (saved ν (3-η/2)) (η/2) v
  refine ⟨P,b,hb,hq.slow (ha.comp hb) (by linarith only [hη']) (by linarith only [hη])
    (half_pos hη), History.profile hν hη hη' (fun _ hv => hv.1.1) (fun _ hv => hv.2) ?_⟩
  intro j k hk ε hε
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨m,hj,hk,hm⟩ := ((eventually_ge_atTop j).and ((eventually_ge_atTop k).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hε))).exists
  filter_upwards [eventually_gt_atTop (a (b m))] with v hv hp
  exact lt_of_not_ge fun h => hp.1.2 ⟨m,hv,j,hj,k,hk,hp.1.1,hm.trans h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length
