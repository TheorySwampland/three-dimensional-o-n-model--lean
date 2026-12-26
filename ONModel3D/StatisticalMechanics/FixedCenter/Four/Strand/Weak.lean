module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand.Tail

/-! First regime of the strong edge estimate. Small weak-edge slope
forces the two merged multiplicities apart except for an exponentially
small error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand

open PhaseDiagram Finset
open Five.Angular (Flow atom Z)
open Arrow (total net law avg mean slope scale cov part joint)
open Merge (charge flux half Orientation)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {k c : E} {n : E → ℕ}

theorem Link.weak (h : Link u v k c) (hoff : ∀ e, u e ≠ v e)
    (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (hc : 0 < J c) (hr : 256 ≤ Real.sqrt (J c))
    (hk : J k ≤ Real.sqrt (J c)) (hsmall : slope u v J t k ≤ Real.sqrt (J c)) :
    slope u v J t c ≤ 1/4 * slope u v J t k + 20 * Real.exp (-Real.sqrt (J c)) := by
  let r := Real.sqrt (J c)
  have hx := (Arrow.hasSum_joint_exp u v hJ t k (1/2)).mul_left (4 * Real.exp (-4*r))
  have hy := (Arrow.hasSum_joint_exp u v hJ t c (-1)).mul_left (16*r * Real.exp (J c/4))
  have hu := (Arrow.hasSum_part u v hJ t k).mul_left (1/4)
  refine (hasSum_le (h.part_cut hoff hJ t hr) (Arrow.hasSum_part u v hJ t c)
    ((hu.add hx).add hy)).trans ?_
  refine (add_le_add (add_le_add le_rfl (high_tail hoff hJ t hsmall hk))
    (low_tail u v hJ t hc hr)).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand
end
