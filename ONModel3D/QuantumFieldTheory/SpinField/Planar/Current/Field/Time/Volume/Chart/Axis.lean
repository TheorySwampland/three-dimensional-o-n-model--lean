module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart.Panel
import Mathlib.Tactic.Linarith

/-! The original short axial dipoles and the opposite row sums used
to estimate their loss after a stop. Both estimates only require
the comparisons on the initial frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart

open MeasureTheory NonGaussian Twist.Row
open Threshold (axial)
open Critical (mem_box_norm slidingConstant slidingConstant_pos)
open Bridge.Chain.Adaptive (axisStep axisStep_norm)
open Relative.Probe (frame frame_inside)
open Retain (Arrival Panel)
open Retain.Calm (Indexed domain response_state)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival}
    {i k : ℕ} {x : Site} {δ : ℝ}

theorem axis_frame (ho : S.o = 0) (hik : i ≤ k) (hx : x ∈ box (3*2^k)) :
    x ∈ frame S.o k ∧ x + axisStep i ∈ frame S.o k := by
  have hf : box (8*2^k) ⊆ frame S.o k := by
    intro z hz
    apply frame_inside
    rwa [Bridge.Prediction.mem_region, ho, sub_zero]
  refine ⟨hf (Critical.Cut.box_subset (by omega) hx), hf (mem_box_norm.mpr ?_)⟩
  have hu := mem_box_norm.mp hx
  have hv := norm_add_le x (axisStep i)
  have hm : (2:ℝ)^i ≤ 2^k := pow_le_pow_right₀ one_le_two hik
  rw [axisStep_norm] at hv
  push_cast at hu ⊢
  linarith only [hu, hv, hm, show 0 < (2:ℝ)^k by positivity]

theorem axis_lower (hi : Indexed S) (hs : frame S.o k ⊆ domain S)
    (hu : Retain.Weak.Interior ν (Retain.Calm.state S S.q) (frame S.o k) δ)
    (hf : ∀ x ∈ frame S.o k, S.q (S.P x) = 1) (ho : S.o = 0)
    (hik : i ≤ k) (hx : x ∈ box (3*2^k)) :
    axial ν (2^i) / 2 ≤ Bridge.response S.graph S.q (S.P x) (S.P (x + axisStep i)) := by
  obtain ⟨ha, hb⟩ := axis_frame ho hik hx
  have h := hu.lower _ hb _ ha
  rw [add_sub_cancel_left, show twoPoint ν (axisStep i) = axial ν (2^i) by
    simp [axisStep, axial]] at h
  rw [Bridge.response_comm, response_state hi, hi.right (hs hb), hi.right (hs ha), hf _ hb, hf _ ha,
    Real.sqrt_one, one_mul, one_mul]
  exact h

def rowCost : ℝ := 2 * (slidingConstant * (↑(32:ℕ):ℝ)^2)

theorem rowCost_pos : 0 < rowCost :=
  mul_pos zero_lt_two (mul_pos slidingConstant_pos (by positivity))

theorem row_sum (hν : IsFreeBoundaryState betaChi ν) (hi : Indexed S)
    (hs : frame S.o k ⊆ domain S) (hp : Panel ν k S.graph S.q S.loc (S.panel k))
    {T : Finset Site} (ht : T ⊆ frame S.o k) (hx : x ∈ frame S.o k) :
    (∑ b ∈ T, Bridge.response S.graph S.q (S.P b) (S.P x)) ≤ rowCost * boxSum ν (2^k) := by
  have hinj : Set.InjOn S.P T :=
    fun _ ha _ hb e => (hi.right (hs (ht ha))).symm.trans
      ((congrArg S.loc e).trans (hi.right (hs (ht hb))))
  have hmem (z : Site) (hz : z ∈ frame S.o k) : S.P z ∈ S.panel k := by
    rw [Arrival.mem_panel, hi.right (hs hz)]
    exact hz
  have he := hp.total hν _ (hmem _ hx)
  rw [rowCost, mul_assoc]
  refine le_trans ?_ he
  have hy : T.image S.P ⊆ S.panel k := Finset.image_subset_iff.mpr fun b hb => hmem _ (ht hb)
  rw [← Finset.sum_image (f := fun j => Bridge.response S.graph S.q j (S.P x)) hinj]
  simp_rw [Bridge.response_comm S.graph S.q _ (S.P x)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hy fun _ _ _ => Bridge.response_nonneg ..

theorem window_row (hν : IsFreeBoundaryState betaChi ν) (hi : Indexed S)
    (hs : frame S.o k ⊆ domain S) (hp : Panel ν k S.graph S.q S.loc (S.panel k))
    (ho : S.o = 0) (hx : x ∈ frame S.o k) :
    (∑ b ∈ box (3*2^k), Bridge.response S.graph S.q (S.P b) (S.P x)) ≤
      rowCost * boxSum ν (2^k) :=
  row_sum hν hi hs hp (fun _ hb => (axis_frame ho le_rfl hb).1) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart
end
