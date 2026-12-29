module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Outer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! A bounded prediction at an inner wall transfers a vanishing
outer reading to the terminal mirror. The number of reflected doublings
may depend on the fixed time shift, and is independent of the index. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical Critical.Interaction NonGaussian Filter MeasureTheory Stress.Fixed
open Selection Selection.Observation Selection.Observation.Estimate
open Discrete (Raw signal signal_nonneg)
open Speed (spacing error exponential)
open Stress.Fixed.Construction Peak.Wall
open Shell (mirror mirror_nonneg)
open Displacement (inBox_bounded mirror_antitone)
open scoped Topology

variable {V : ℝ → Raw} {T : Template (signal V)} {α κ ξ t₀ K : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
open Set

private theorem wall_ratio {u : ℝ} (hu : u ≤ 0) :
    ∃ j : ℕ, ∀ᶠ s in atTop,
      8 * initial (1/64) (s+u) < initial (1/4) (s+u) ∧
      2 * initial (1/4) (s+u) ≤ terminal (s+u) ∧
      initial (1/4) (s+u) ≤ 16*terminal s ∧
      16 * terminal s ≤ initial (1/4) (s+u) + 2^j * initial (1/4) (s+u) := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (256 * Real.exp (-u)) one_lt_two
  refine ⟨j,?_⟩
  filter_upwards [(tendsto_atTop_add_const_right atTop u tendsto_id).eventually
    ((tendsto_initial (by norm_num : (0:ℝ) < 1/4)).eventually_gt_atTop 1)] with s hs
  let m := initial (1/4) (s+u)
  let N := terminal (s+u)
  have hp : 1 < (m:ℝ) := by exact_mod_cast hs
  have hm : (m:ℝ) ≤ 1/4 * (N:ℝ) := Nat.floor_le (by positivity)
  have hn : 1/4 * (N:ℝ) < m + 1 := Nat.lt_floor_add_one _
  have h₁ : 8 * (initial (1/64) (s+u):ℝ) < m := by
    have hb : (initial (1/64) (s+u):ℝ) ≤ 1/64 * N := Nat.floor_le (by positivity)
    linarith only [hb,hn,hp]
  have h₂ : (2:ℝ) * m ≤ N := by linarith only [hm,hp]
  have h₃ : N ≤ terminal s := Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))
  have h₄ : (terminal s:ℝ) ≤ 16 * m * Real.exp (-u) := by
    refine (Nat.floor_le (Real.exp_pos s).le).trans ?_
    rw [show s = s+u + -u by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [show Real.exp (s+u) < (N:ℝ)+1 from Nat.lt_floor_add_one _,hn,hp])
      (Real.exp_pos _).le
  have h₂' : 2*m ≤ N := by exact_mod_cast h₂
  refine ⟨by exact_mod_cast h₁,h₂',show m ≤ 16*terminal s by omega,?_⟩
  have h₅ : (16:ℝ) * terminal s ≤ m + (2:ℝ)^j * m := by
    linarith only [h₄,mul_lt_mul_of_pos_right hj (by linarith : 0 < (m:ℝ)),hp]
  exact_mod_cast h₅

theorem inner_zero (hν : IsFreeBoundaryState betaChi ν)
    (h : Table V T α κ ξ t₀ K) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {u : ℝ} (hu : u ≤ 0)
    (hz : Tendsto (fun i => mirror ν (T.X (t i+u)) (16*terminal (t i))) atTop (𝓝 0)) :
    Tendsto (fun i => mirror ν (T.X (t i+u)) (terminal (t i+u))) atTop (𝓝 0) := by
  obtain ⟨j,hwall⟩ := wall_ratio hu
  obtain ⟨D,hD,hpin⟩ := WallGate.heatedPinning Current.bounded_twist
  obtain ⟨B,hb⟩ := h.fixed (by norm_num : (1/64:ℝ) ∈ Ioo 0 1)
  have hs := tendsto_atTop_add_const_right atTop u ht
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun _ =>
    hb.trans_le (mirror_nonneg ..),?_⟩
  intro ε he
  obtain ⟨C,hC,ho⟩ := outer hν (by positivity : 0 < D*|B|+1) (half_pos he) j
  have hc := hz.const_mul C
  rw [mul_zero] at hc
  filter_upwards [ht.eventually hwall,hs.eventually hb,hs.eventually T.bounded,
    hs.eventually (T.localize _ (by norm_num : (0:ℝ) < 1/4)),
    hs.eventually (T.localize _ (by norm_num : (0:ℝ) < 1/64)),
    hs.eventually ((tendsto_initial (by norm_num : (0:ℝ) < 1/64)).eventually_gt_atTop 0),
    hc.eventually (gt_mem_nhds (half_pos he))] with i hw hp hX hx hy hi hsmall
  have hm := Shell.mirror_le_prediction_bounded hν hi hD
    (hpin betaChi Threshold.betaChi_pos.le le_rfl _ hi).1 hX hy hw.1
  have ha := hm.trans (mul_le_mul_of_nonneg_left (hp.trans (le_abs_self B)) hD.le)
  have h' := ho hX hx hw.2.2.1 hw.2.2.2 zero_lt_one
    (ha.trans (by rw [mul_one]; exact le_add_of_nonneg_right zero_le_one))
  have hb' := mirror_antitone hν (inBox_bounded ν hX hx) (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) hw.2.1
  refine (hb'.trans h').trans_lt ?_
  rw [mul_one,add_comm]
  exact (add_lt_add_left hsmall _).trans_eq (add_halves ε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
