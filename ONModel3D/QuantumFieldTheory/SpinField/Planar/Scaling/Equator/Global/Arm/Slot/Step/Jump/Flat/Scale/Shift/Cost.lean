module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Shift.Row
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The initial piece of each shifted arm has bounded length.
After its removal the remaining work is the difference of two
moments and the change in their linear weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Shift

open Set MeasureTheory Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {M K A P N c ε : ℝ}
    {H : ℝ → ℝ → ℝ} {E : ℝ → ℝ}

theorem Quota.moment_bound (h : Quota H A P c) (ha : 0 < A) (hp : 10*A ≤ P)
    (hn : N ∈ Icc P (3*P)) : |moment H A N| ≤ 3*P*c := by
  have h₁ : 2*A ≤ N := by linarith only [ha,hp,hn.1]
  exact h.limit hn.1 le_rfl h₁ le_rfl
    (f := id) (fun _ hl => (abs_of_nonneg ((by linarith only [ha] : 0 ≤ 2*A).trans hl.1)).trans_le
      (hl.2.trans hn.2))
    (by linarith only [hp,ha])

theorem Quota.row_bound (h : Quota H A P c) (ha : 0 < A) (hp : 10*A ≤ P)
    (hn : P ≤ N) :
    |row H A N - (moment H A (N+A/2) - moment H A N)| ≤ 4*A*c := by
  let d := A/2
  have hd : 0 ≤ d := (half_pos ha).le
  have h₁ : 2*A ≤ 2*A+d := le_add_of_nonneg_right hd
  have h₂ : 2*A+d ≤ N+d := add_le_add_left (by linarith only [hp,ha,hn]) d
  have h₃ : P ≤ N+d := hn.trans (le_add_of_nonneg_right hd)
  let f (x : ℝ) := x * H (N+d) x
  have hi := (h _ h₃).1
  have hj : IntervalIntegrable (H (N+d)) volume (2*A+d) (N+d) :=
    hi.mono_set (by rw [uIcc_of_le h₂,uIcc_of_le (h₁.trans h₂)]; exact Icc_subset_Icc_left h₁)
  have hh : IntervalIntegrable (H (N+d)) volume (2*A) (2*A+d) :=
    hi.mono_set (by rw [uIcc_of_le h₁,uIcc_of_le (h₁.trans h₂)]; exact Icc_subset_Icc_right h₂)
  have hu : IntervalIntegrable (fun x => H (N+d) (x+d)) volume (2*A) N := by
    simpa only [add_sub_cancel_right] using hj.comp_add_right d
  have he : |∫ x in (2*A)..(2*A+d), f x| ≤ 3*A*c := by
    refine h.limit h₃ le_rfl h₁ h₂ (f := id) ?_ (by positivity)
    intro l hl
    rw [id,abs_of_nonneg ((by positivity : 0 ≤ 2*A).trans hl.1)]
    unfold d at hl
    linarith only [hl.2,ha]
  have hv : |∫ x in (2*A+d)..(N+d), d * H (N+d) x| ≤ A*c :=
    h.limit h₃ h₁ h₂ le_rfl (f := fun _ => d)
      (fun _ _ => (abs_of_nonneg hd).trans_le (half_le_self ha.le)) ha.le
  have hj' : IntervalIntegrable f volume (2*A+d) (N+d) := hj.continuousOn_mul continuous_id.continuousOn
  have hh' : IntervalIntegrable f volume (2*A) (2*A+d) := hh.continuousOn_mul continuous_id.continuousOn
  have hi' : IntervalIntegrable (fun x => x * H N x) volume (2*A) N :=
    (h N hn).1.continuousOn_mul continuous_id.continuousOn
  have ht := intervalIntegral.integral_comp_add_right (a := 2*A) (b := N)
    (fun y => f y - d * H (N+d) y) d
  rw [intervalIntegral.integral_sub hj' (hj.const_mul d)] at ht
  have hw : row H A N - (moment H A (N+d) - moment H A N) =
      -((∫ x in (2*A)..(2*A+d), f x) + ∫ x in (2*A+d)..(N+d), d * H (N+d) x) := by
    have hg (x : ℝ) : x * (H (N+d) (x+d) - H N x) =
        (f (x+d) - d*H (N+d) (x+d)) - x * H N x := by unfold f; ring
    have hf (x : ℝ) : f (x+d) - d*H (N+d) (x+d) = x * H (N+d) (x+d) := by unfold f; ring
    change (∫ x in (2*A)..N, x * (H (N+d) (x+d) - H N x)) -
      ((∫ x in (2*A)..(N+d), f x) - ∫ x in (2*A)..N, x * H N x) = _
    simp_rw [hg]
    rw [intervalIntegral.integral_sub (by simp_rw [hf]; exact hu.continuousOn_mul continuous_id.continuousOn) hi',ht,←intervalIntegral.integral_add_adjacent_intervals hh' hj']
    ring
  change |row H A N - (moment H A (N+d) - moment H A N)| ≤ _
  rw [hw,abs_neg]
  exact (abs_add_le _ _).trans ((add_le_add he hv).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Shift
end
