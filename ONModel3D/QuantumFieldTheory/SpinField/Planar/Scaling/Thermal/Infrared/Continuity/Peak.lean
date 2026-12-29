module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity.Sample
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity.Record

/-! A record of the limiting wall costs can be realized as a strict
record before taking the limit. The selected original cost dominates
the limiting costs of every earlier wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity

open Critical.Interaction Filter
open scoped Topology
open Mode (power power_pos)

variable {m : ℝ → ℝ → ℝ} {S : ℕ → ℝ} {D e : ℝ}

def value (m : ℝ → ℝ → ℝ) (e r : ℝ) (j : ℕ) := power e j * m r (2^j*r)

def peak (m : ℝ → ℝ → ℝ) (e : ℝ) (S : ℕ → ℝ) (j : ℕ) := power e j * level m S j

def Unbounded (m : ℝ → ℝ → ℝ) (e : ℝ) (S : ℕ → ℝ) : Prop :=
  ∀ B > (0:ℝ), ∃ j, B < peak m e S j

theorem record (h : Unbounded m e S) (n : ℕ) :
    ∃ k ≥ n, ∃ B > (0:ℝ), B < peak m e S (k+1) ∧ ∀ i ≤ k, peak m e S i < B := by
  classical
  obtain ⟨l,_,hl⟩ := (Finset.range (n+1)).exists_max_image (peak m e S)
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  let X := max 0 (peak m e S l) + 1
  have hX : 0 < X := add_pos_of_nonneg_of_pos (le_max_left ..) zero_lt_one
  have hu := h X hX
  let j := Nat.find hu
  have hj : X < peak m e S j := Nat.find_spec hu
  have hn : n < j := by
    by_contra! hle
    exact hj.not_ge ((hl j (Finset.mem_range.mpr (by omega))).trans
      ((le_max_right ..).trans (le_add_of_nonneg_right zero_le_one)))
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  obtain ⟨B,hB,hB'⟩ := exists_between hj
  refine ⟨k,by omega,B,hX.trans hB,by rw [hk] at hB'; exact hB',fun i hi => ?_⟩
  exact (le_of_not_gt (Nat.find_min hu (show i < j by omega))).trans_lt hB

theorem retain (hw : WallBound m D) (hS : Tendsto S atTop atTop) {k : ℕ} {B : ℝ}
    (hB : 0 < B) (hin : B < peak m e S (k+1)) (hout : ∀ i ≤ k, peak m e S i < B) :
    ∃ᶠ i in atTop, (∃ z, Selected m e (S i) k z) ∧
      ∀ j ≤ k, peak m e S j < value m e (S i) (k+1) := by
  have ht (j : ℕ) : IsBoundedUnder (· ≤ ·) atTop (fun i => m (S i) (2^j * S i)) :=
    isBoundedUnder_of_eventually_le ((hw.row hS j).mono fun _ hi => hi.2)
  have hu : ∀ᶠ i in atTop, ∀ j ∈ Set.Iic k, value m e (S i) j < B := by
    refine (eventually_all_finite (Set.finite_Iic k)).mpr fun j hj => ?_
    have hl := (lt_div_iff₀' (power_pos e j)).mpr (hout j hj)
    exact (eventually_lt_of_limsup_lt hl (ht j)).mono fun _ hi =>
      (lt_div_iff₀' (power_pos e j)).mp hi
  have hb := isBoundedUnder_of_eventually_ge ((hw.row hS (k+1)).mono fun _ hi => hi.1)
  have hi : ∃ᶠ i in atTop, B < value m e (S i) (k+1) :=
    (frequently_lt_of_lt_limsup hb.isCoboundedUnder_le
      ((div_lt_iff₀' (power_pos e (k+1))).mpr hin)).mono fun _ h =>
        (div_lt_iff₀' (power_pos e (k+1))).mp h
  refine (hi.and_eventually hu).mono fun i h => ?_
  exact ⟨normalize (hB.trans h.1) (fun j hj => ((h.2 j hj).trans h.1).le),
    fun j hj => (hout j hj).trans h.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity
end
