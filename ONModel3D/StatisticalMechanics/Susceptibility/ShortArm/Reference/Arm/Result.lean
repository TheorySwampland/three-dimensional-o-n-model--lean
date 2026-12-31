module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Arm.Definition
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Arm.Bound
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Wall.Result
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Contact.Result
import Mathlib.Tactic

/-! A transverse pair on the periodic graph dominates the weighted
connection inside the embedded box. The strong wall estimate pays
for the endpoint cutoff at any prescribed inverse power. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Arm

open Filter PhaseDiagram.Threshold
open FixedCenter.Large.Response (tilt continuous_tilt)

variable {N : ℕ+} {β h : ℝ} {a j : Fin N}

theorem decay (hN : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 ≤ h) (hs : h = 0 → β ∉ divergenceSet N)
    (haj : a ≠ j) (P Q : ℕ) : Decay a j β h P Q := by
  have ht := Reference.Wall.decay hN hβ hh hs Q (pairPower P)
  unfold Reference.Wall.Decay at ht
  unfold Decay
  filter_upwards [ht, eventually_ge_atTop 3,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (12*β+1)]
    with n hw hn hC r hl hr
  filter_upwards [hw r hl hr] with L hL
  refine ⟨hL.1,fun x hx hd => ?_⟩
  refine bound hβ.le hn hC hr hd (ShortArm.Wall.add_continuous
    (continuous_tilt β (project L) j h) _ _ _) (fun i => project L i.val) ?_
  intro y hy
  exact (Contact.pair_le hβ.le haj hL.1 hx (Finset.mem_filter.mp hy).1 h ((n:ℝ)^Q)).trans
    ((le_abs_self _).trans (hL.2 a j haj x hx hd y hy))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Arm
