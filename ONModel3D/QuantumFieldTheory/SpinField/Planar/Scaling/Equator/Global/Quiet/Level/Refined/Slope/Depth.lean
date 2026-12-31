module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the angular subdivision only after the common table
and the exponent of its schedule have been obtained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slope

open Set Filter MeasureTheory Real
open Refined.Latitude (belt widths)
open Refined.Bow (pitch)
open Loop (patch Weight)
open scoped Topology

variable {u : ℝ} {B : ℕ}

theorem interval (hu : u ∈ Ioc (0:ℝ) 1) :
    ∃ k : ℕ, 1 ≤ k ∧ 2*π/2^k ∈ Icc (u/2) u := by
  have hp := hu.1
  have hx : ∃ k : ℕ, 2*π/2^k ≤ u := by
    obtain ⟨k,hk⟩ := ((tendsto_const_nhds (x := 2*π)).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)) |>.eventually_lt_const hp).exists
    exact ⟨k,hk.le⟩
  let k := Nat.find hx
  have hm : 2*π/2^k ≤ u := Nat.find_spec hx
  have hk : 1 ≤ k := by
    by_contra! hn
    rw [show k = 0 by omega,pow_zero,div_one] at hm
    linarith only [hm,hu.2,pi_gt_three]
  have hh : u < 2*π/2^(k-1) := lt_of_not_ge (Nat.find_min hx (by show k-1 < k; omega))
  refine ⟨k,hk,?_,hm⟩
  rw [show (2:ℝ)^k = 2^(k-1)*2 by rw [← pow_succ,Nat.sub_add_cancel hk],← div_div]
  exact div_le_div_of_nonneg_right hh.le zero_le_two

def depth (B : ℕ) (h : ℝ) :=
  if hh : h^B ∈ Ioc (0:ℝ) 1 then (interval hh).choose else 1

theorem chosen (B : ℕ) (hu : u ∈ Ioc (0:ℝ) 1) :
    1 ≤ depth B u ∧ 2*π/(2:ℝ)^depth B u ∈ Icc (u^B/2) (u^B) := by
  have hh : u^B ∈ Ioc (0:ℝ) 1 :=
    ⟨pow_pos hu.1 B,pow_le_one₀ hu.1.le hu.2⟩
  rw [depth,dite_eq_left hh]
  exact (interval hh).choose_spec

def mesh (e : Bool) (j : ℕ) := Bow.step (2^j) e

theorem shrinks (e : Bool) : Tendsto (mesh e) atTop (𝓝[>] 0) := by
  have h := Loop.arc_tendsto.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℕ)))
  cases e
  · exact h
  apply tendsto_nhdsWithin_iff.mpr
  have he := (h.mono_right nhdsWithin_le_nhds).const_mul 2
  rw [mul_zero] at he
  exact ⟨he,(h.eventually self_mem_nhdsWithin).mono fun _ hh => mul_pos two_pos hh⟩

theorem small (e : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, mesh e j ∈ Ioc (0:ℝ) ε :=
  (shrinks e).eventually (Ioc_mem_nhdsGT hε)

theorem fine (hB : 0 < B) (e : Bool) :
    Tendsto (fun j => π/(2:ℝ)^depth B (mesh e j)) atTop (𝓝 0) := by
  have h := ((shrinks e).mono_right nhdsWithin_le_nhds).pow B
  rw [zero_pow hB.ne'] at h
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ h
  filter_upwards [small e one_pos] with j hj
  exact (div_le_div_of_nonneg_right (by linarith only [pi_pos] : π ≤ 2*π)
    (by positivity)).trans (chosen B hj).2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slope
end
