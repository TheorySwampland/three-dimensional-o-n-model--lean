module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass.Threshold

/-! Embed one translated interval in the middle of each block.
All rows of the resulting schedule have the critical temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse

open Filter NonGaussian
open Scaling.Thermal (m m_betaChi)
open Scaling.Thermal.Length (Band)
open Scaling.Thermal.Length.Return (middle Schedule block_grows middle_shift)
open Scaling.Thermal.Length.Marked.Series (middle_bounds)
open IntegerCharge.Growth.History (count)

def critical : Band := ⟨betaChi,half_le_self NonGaussian.Threshold.betaChi_pos.le,le_rfl⟩
def index (z : ℕ → ℕ) (k : ℕ) := z (Nat.log 8 k) + k
def marks (z : ℕ → ℕ) (E : Set ℕ) : Set ℕ := {k | k ∈ middle ∧ index z k ∈ E}

def row (z : ℕ → ℕ) : Schedule 0 where
  b _ := critical
  u k := index z k + 2
  grows := tendsto_atTop_mono (f := id) (fun k => show k ≤ index z k + 2 by unfold index; omega) tendsto_id
  window := by intro k; change (2:ℝ)^_ * m betaChi ≤ 0; rw [m_betaChi,mul_zero]
  vanishing := by
    simp only [show (critical:ℝ) = betaChi from rfl,m_betaChi,mul_zero]
    exact tendsto_const_nhds
  moves := by
    intro d
    filter_upwards [middle_shift d,eventually_ge_atTop d] with k hs hk he
    obtain ⟨h₁,h₂⟩ := hs he
    exact ⟨rfl,by simp only [index,h₁]; omega,rfl,by simp only [index,h₂]; omega⟩

theorem count_marks (z : ℕ → ℕ) (E : Set ℕ) (s : ℕ) :
    count E (z s + 2*8^s) (z s + 4*8^s) ≤
      count (marks z E) 0 (4 * 8^s) := by
  classical
  unfold count
  let v := z s
  refine Finset.card_le_card_of_injOn (fun j => j - v) ?_ ?_
  · intro j hj
    obtain ⟨hj,hmem⟩ := Finset.mem_filter.mp hj
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hj
    change v + 2 * 8^s ≤ j at hl
    change j < v + 4 * 8^s at hu
    have he : Nat.log 8 (j - v) = s :=
      Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
    change j - v ∈ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _,by omega⟩,?_,?_⟩
    · exact ⟨s,by omega,by omega⟩
    · unfold index
      rw [he, Nat.add_sub_of_le (show v ≤ j by omega)]
      exact hmem
  · intro i hi j hj he
    have h₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1
    have h₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1
    change i - v = j - v at he
    unfold v at he
    omega

theorem dense {z : ℕ → ℕ} {E : Set ℕ} {ζ : ℝ} (hζ : 0 < ζ)
    (he : ∀ r : ℕ, ζ/2 * (↑(2*8^r:ℕ):ℝ) ≤
      count E (z r + 2*8^r) (z r + 4*8^r)) :
    IntegerCharge.Growth.Return.Dense (marks z E) := by
  refine ⟨ζ/4,by positivity,frequently_atTop.mpr fun r => ?_⟩
  have hr : r < 8^r := Nat.lt_pow_self (by decide)
  refine ⟨4*8^r,by omega,?_⟩
  refine le_trans ?_ ((he r).trans (Nat.cast_le.mpr (count_marks z E r)))
  push_cast
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse
