module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen.Budget

/-! A cube at the smaller scale is covered by at most twenty-seven cells
of the dyadic panel. The test uses the terminal radii of the full bridge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen

open MeasureTheory Filter NonGaussian Threshold Bridge Bridge.Chain
open Long.Cone Long.Cone.Calm
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open Scaling.Record.Contact (Annulus)
open Scaling.Record
open scoped ENNReal Classical

open Prediction (observedSites region)
open Relative.Probe (frame_inside base)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

variable {ν : Law} {V : Annulus} {N j k : ℕ} {τ : ℝ}

def excess (ν : Law) (V : Annulus) (j k : ℕ) (τ : ℝ) (x : ↥(box N)) : Reading ↥(box N) :=
  fun r => if Overflow ν V j k τ r then ENNReal.ofReal (1-r x) else 0

theorem measurable_overflow (ν : Law) (V : Annulus) (j k : ℕ) (τ : ℝ) :
    MeasurableSet {r : ↥(box N) → ℝ | Overflow ν V j k τ r} := by
  unfold Overflow
  simp only [Set.ofPred_exists,Set.ofPred_and]
  refine MeasurableSet.iUnion fun z => MeasurableSet.inter ?_
    (measurableSet_lt measurable_const (by unfold Marked.stay; fun_prop))
  by_cases hz : z ∈ box ((V.C+3)*2^j) <;> simp [hz]

theorem measurable_excess (ν : Law) (V : Annulus) (j k : ℕ) (τ : ℝ) (x : ↥(box N)) :
    Measurable (excess ν V j k τ x) := by
  apply Measurable.ite (measurable_overflow _ _ _ _ _)
  · exact (show Measurable (fun r : ↥(box N) → ℝ => 1-r x) by fun_prop).ennreal_ofReal
  exact measurable_const

private theorem inside {z y : Site} (hz : z ∈ box ((V.C+3)*2^j))
    (hy : y ∈ region z (2^(j-k))) :
    y ∈ Relative.Probe.frame 0 (j+depth V) ∧ ∀ a, |y a - z a| ≤ (2:ℤ)^(j-k) := by
  rw [Prediction.mem_region,box_mem_iff] at hy
  rw [box_mem_iff] at hz
  have ht := box_room V j
  have hi := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le j k)
  have hj := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right j (depth V))
  have hu : (V.C+3)*2^j + 2^(j-k) ≤ 8*2^(j+depth V) := by
    rw [show V.C+3 = V.C+2+1 by omega,add_mul,one_mul]
    omega
  constructor
  · apply frame_inside
    rw [Prediction.mem_region,sub_zero,box_mem_iff]
    intro a
    have h := hy a
    rw [Pi.sub_apply] at h
    have := hz a
    omega
  intro a
  have h := hy a
  rw [Pi.sub_apply] at h
  exact_mod_cast abs_le.mpr h

theorem overflow_cell {s : ↥(box N) → ℝ} (hs : s ≤ 1) (hk : k ≤ j)
    (ho : Overflow ν V j k τ s) :
    ENNReal.ofReal (τ * Contact.clock ν j) ≤
      27 * cellMax (base 0 (j+depth V)) (j-k) (5+(k+depth V)) s := by
  obtain ⟨z,hz,ho⟩ := ho
  have he (S : Finset ↥(box N)) : ENNReal.ofReal (Marked.stay S s) =
      ∑ y ∈ S, ENNReal.ofReal (1-s y) :=
    ENNReal.ofReal_sum_of_nonneg fun y _ => sub_nonneg.mpr (hs y)
  refine (ENNReal.ofReal_le_ofReal ho.le).trans ?_
  rw [he]
  refine (Adaptive.near_sum _ (base 0 (j+depth V)) (j-k) (5+(k+depth V)) z (fun y hy => ?_)).trans ?_
  · obtain ⟨ha,hb⟩ := inside hz ((Prediction.mem_observedSites _ _ _).mp hy)
    rw [show j-k + (5 + (k + depth V)) = 5+(j+depth V) by omega]
    exact ⟨ha,hb⟩
  simp only [← he]
  exact Adaptive.near_sup _

theorem excess_crossing (a : ↥(box N)) {s : ↥(box N) → ℝ} (hs : s ≤ 1) (hk : k ≤ j) :
    ENNReal.ofReal (τ * Contact.clock ν j) *
      (∑ x ∈ observedSites (box N) (Contact.region V j), excess ν V j k τ x s) ≤
      crossing 1 (ball (chart a) (j+depth V) 4) (base 0 (j+depth V))
        (j-k) (5+(k+depth V)) 0 s := by
  by_cases ho : Overflow ν V j k τ s
  · simp only [excess,ite_eq_left ho,crossing,Nat.zero_add,pow_one,Pi.one_apply]
    refine mul_le_mul' ((overflow_cell hs hk ho).trans (le_mul_of_one_le_left zero_le ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx =>
        mark_ball a ((Prediction.mem_observedSites _ _ _).mp hx)) fun _ _ _ => zero_le)
    norm_num
  simp [excess,ho]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen
