module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Ends
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Split the difference into a common-window term and the two boundary contributions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Motion (D)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

open Source (quadratic quadratic_nonneg)
open Source.Motion (Q Q_nonneg D_pos quadratic_atPoint quadratic_norm shiftTime atPoint)
open Source.Cap (gate gate_zero window window_range opposite_origin)
open Source.Lattice (quadratic_lower)
open Equator.Quiet.Sphere (chord)
variable {x y : Point 2} {n m j a b σ t v R B C H K s : ℝ}

variable {F G : Frame} {w w' : Window}

theorem mask_gap (hb : Band m n σ) (hk : 0 ≤ K) (hh : 0 ≤ H) (he : Cheap m σ K H)
    (hs : Small G w' n σ K) (hl : Large G w' n σ H) (x : Point 2) :
    |(mask m σ x-mask n σ x)*piece G w' 0 σ x| ≤ exp (-(m/16))*weight ‖x‖ := by
  have hm := hb.large
  have hu := Band.diagonal hm hb.curve
  by_cases hx : mask m σ x = mask n σ x
  · rw [hx,sub_self,zero_mul,abs_zero]
    exact mul_nonneg (exp_pos _).le (weight_nonneg x)
  have hg : ‖x‖ ∉ Icc (exp (-(m/4))) (exp (m/4)) :=
    fun h => hx ((hu.middle h).trans (hb.middle h).symm)
  have hd : ‖x‖ ∈ Icc (exp (-(4*m/5))) (exp (4*m/5)) ∧ log (D σ x) ≤ 2*m := by
    by_cases hp : mask m σ x = 0
    · have hq : mask n σ x ≠ 0 := fun he => hx (hp.trans he.symm)
      exact ⟨hb.support hq,by linarith only [(hb.interval hq).2,hb.time.2,hm]⟩
    exact ⟨hu.support hp,by linarith only [(hu.interval hp).2,hm]⟩
  have hi : ‖x‖ ∈ Icc (exp (-n)) (exp m) :=
    ⟨(exp_le_exp.mpr (by linarith only [hm,hb.time.1])).trans hd.1.1,
      hd.1.2.trans (exp_le_exp.mpr (by linarith only [hm]))⟩
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (ends hb hk hh he hs hl hi hd.2 hg)
  have h₁ := mask_mem m σ x
  have h₂ := mask_mem n σ x
  exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.2],by linarith only [h₂.1,h₁.2]⟩

theorem difference (h : Seam.Matched F G w w' m) (hb : Band m n σ)
    (hf : Joint F w σ) (hg : Joint G w' σ) (hk : 0 ≤ K) (hh : 0 ≤ H) (he : Cheap m σ K H)
    (hs : Small G w' n σ K) (hl : Large G w' n σ H) :
    |Seam.B F w m 1 σ-Seam.B G w' n 0 σ| ≤ 2*exp (-(m/16))*mass := by
  have hu := Band.diagonal hb.large hb.curve
  rw [total,total,← integral_sub (hf.integrable hu 1) (hg.integrable hb 0)]
  apply weigh
  intro x _
  have hi : |mask m σ x*(piece F w 1 σ x-piece G w' 0 σ x)| ≤
      exp (-(m/16))*weight ‖x‖ := by
    by_cases hx : mask m σ x = 0
    · rw [hx,zero_mul,abs_zero]
      exact mul_nonneg (exp_pos _).le (weight_nonneg x)
    rw [abs_mul,abs_of_nonneg (mask_mem ..).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mask_mem ..).2).trans
      (paired_piece h hu hf hg hx)
  change |slice F w m 1 σ x - slice G w' n 0 σ x| ≤ _
  rw [show slice F w m 1 σ x - slice G w' n 0 σ x =
    mask m σ x*(piece F w 1 σ x-piece G w' 0 σ x) +
    (mask m σ x-mask n σ x)*piece G w' 0 σ x by unfold slice; ring, mul_assoc 2,two_mul]
  exact (abs_add_le ..).trans (add_le_add hi (mask_gap hb hk hh he hs hl x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
