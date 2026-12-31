module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Ward
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The reference average determines the change of the local
magnetic unit in units of the scalar amplitude. Subtract at the
same physical hole before taking either limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference

open Filter MeasureTheory Real Set
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile (bump bump_integral smooth codim)
open scoped Topology

def increment (F : Frame) (a s : ℝ) :=
  (codim F.ν (F.t+s) - codim F.ν F.t) / a

theorem signed_bump (F : Frame) (L h s : ℝ) :
    signed F bump L h s + smooth F.ν (deriv bump) (F.t+s) / 2 =
      F.coefficient h s - F.traceAverage L h s := by
  rw [signed, Frame.coefficient, Frame.traceAverage, codim]
  simp only [mul_sub, ← mul_div_assoc]
  rw [integral_sub (bump_int.mul_const _) ((integrable_trace F L h s).div_const _),
    integral_div, integral_mul_const, bump_integral]
  ring

theorem coefficient_delta (F : Frame) (a h s : ℝ) :
    F.coefficient h s / a - F.coefficient h 0 / a = increment F a s := by
  rw [Frame.coefficient, Frame.coefficient, add_zero, increment]
  ring

def Observed (u : Ultrafilter ℕ) (F : ℕ → Frame) (L a : ℕ → ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ s, ∀ᶠ r in atTop, Tendsto (fun i => (F i).traceAverage (L i) (exp (-r)) s / a i)
    u (𝓝 (φ (r+s)))

variable {u : Ultrafilter ℕ} {F : ℕ → Frame} {L a : ℕ → ℝ} {φ : ℝ → ℝ}
    (hw : Ward u F L a) (ha : ∀ᶠ i in u, 0 < a i) (ho : Observed u F L a φ)

include hw ha ho

theorem coefficient_close (s : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in atTop, ∀ᶠ i in u,
      dist ((F i).coefficient (exp (-r)) s / a i) (φ (r+s)) < ε := by
  have ht : Tendsto (fun r : ℝ => exp (-r)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_neg_atTop_nhds_zero, .of_forall fun _ => exp_pos _⟩
  filter_upwards [ho s, ht.eventually (hw _ test_bump (|s|+1) (by positivity) _ (half_pos he))]
    with r hr hq
  filter_upwards [ha, hq, Metric.tendsto_nhds.mp hr _ (half_pos he)] with i hi hj hk
  have hd := hj s (lt_add_one _).le
  rw [signed_bump] at hd
  have hh : dist ((F i).coefficient (exp (-r)) s / a i)
      ((F i).traceAverage (L i) (exp (-r)) s / a i) ≤ ε/2 := by
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hi, div_le_iff₀ hi]
    exact hd
  exact ((dist_triangle _ _ _).trans_lt (add_lt_add_of_le_of_lt hh hk)).trans_eq (add_halves ε)

def shiftValue (φ : ℝ → ℝ) (s : ℝ) := limUnder atTop fun r => φ (r+s) - φ r

theorem increment_limit (s : ℝ) :
    Tendsto (fun i => increment (F i) (a i) s) u (𝓝 (shiftValue φ s)) ∧
    Tendsto (fun r => φ (r+s) - φ r) atTop (𝓝 (shiftValue φ s)) := by
  refine matched fun ε he => ?_
  filter_upwards [coefficient_close hw ha ho s (half_pos he),
    coefficient_close hw ha ho 0 (half_pos he)] with r hr hs
  filter_upwards [hr, hs] with i hi hj
  rw [add_zero] at hj
  rw [← coefficient_delta _ _ (exp (-r))]
  exact ((dist_sub_sub_le ..).trans_lt (add_lt_add hi hj)).trans_eq (add_halves ε)

theorem increment_add (s t : ℝ) : shiftValue φ (s+t) = shiftValue φ s + shiftValue φ t := by
  have ha' := (increment_limit hw ha ho s).2
  have hb := (increment_limit hw ha ho t).2.comp (tendsto_atTop_add_const_right atTop s tendsto_id)
  refine tendsto_nhds_unique (increment_limit hw ha ho (s+t)).2 ((ha'.add hb).congr fun r => ?_)
  change φ (r+s) - φ r + (φ (r+s+t) - φ (r+s)) = _
  rw [← add_assoc r s t]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference
end
