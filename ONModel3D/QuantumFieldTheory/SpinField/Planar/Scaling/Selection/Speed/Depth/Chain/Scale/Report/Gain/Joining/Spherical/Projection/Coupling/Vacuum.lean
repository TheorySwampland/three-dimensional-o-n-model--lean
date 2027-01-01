module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Reflected.Direction

/-! The empty physical column has a regular and a spherical copy
but no mixed component. Its value and price do not depend on the cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Mark (negative)
open Mark.Orbit (polarity push)
open Slot (Mass)
open Mixed (Graph)
open Registration (Model)
open Letter.Period.Magnetic (N)
open Atlas (Cell)
open scoped Classical

variable {κ : Type} {F : Frame κ}


open Letter.Period.Magnetic

variable (M : Model F) (F' : Frame κ) (u : ℝ) (η : Wide) (n : ℕ)

def empty (M : Model F) (F' : Frame κ) (u : ℝ) (η : Wide) (n : ℕ) : Carrier.Common (Mass F' u) :=
  ((Report.vacuum F' u η,M.raw (1/(n:ℝ)) Registration.vacuum),0)

theorem empty_total : Carrier.total (empty M F' u η n) = M.raw (1/(n:ℝ)) Registration.vacuum :=
  add_zero _

theorem spin_empty : spin (empty M F' u η n) = empty M F' u η n := by
  have h : polarity negative Registration.vacuum.word = 1 :=
    Finset.prod_eq_one fun i _ => Fin.elim0 i
  rw [empty,spin_apply]
  simp only [Coordinate.vacuum_fixed,Polarity.neg_raw,h,one_smul,map_zero]

theorem mirror_vacuum : Registration.vacuum.mirror = Registration.vacuum := by
  apply Graph.code.injective
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (funext fun i => Fin.elim0 i)
    (Subtype.ext (funext fun i => Fin.elim0 i))))

theorem reflect_empty : Reflected.change Reflected.action (empty M F' u η n) = empty M F' u η n := by
  change ((Report.vacuum F' u η,Reflected.reflect (M.raw (1/(n:ℝ)) Registration.vacuum)),
    Reflected.reflect 0) = _
  rw [Reflected.raw,mirror_vacuum,map_zero]
  rfl

theorem sign_reflect (x : Carrier.Common (Mass F' u)) :
    Reflected.change Reflected.action (spin x) = spin (Reflected.change Reflected.action x) := by
  change ((push negative x.1.1,Reflected.reflect (Polarity.neg x.1.2)),Reflected.reflect (Polarity.neg x.2)) = _
  rw [Reflected.commute,Reflected.commute]
  rfl

theorem side_spin (i : Cell n) (x : Carrier.Common (Mass F' u)) :
    Reflected.change (Reflected.side i) (spin x) = spin (Reflected.change (Reflected.side i) x) := by
  rw [Reflected.change_apply,spin_apply,Reflected.change_apply,spin_apply]
  simp only [Reflected.side_neg]

theorem vacuum_price (s : ℝ) : M.price s Registration.vacuum = Real.exp M.loss := by
  have hc : count Registration.vacuum.word.2 = 0 := Finset.sum_eq_zero fun i _ => Fin.elim0 i
  have hg : Registration.vacuum.gap s = 0 := by
    have : IsEmpty (Fin Registration.vacuum.word.1) := inferInstanceAs (IsEmpty (Fin 0))
    simp [Graph.gap,Atlas.Gap.total,Atlas.Gap.density,Atlas.Gap.mass,Atlas.Gap.cover]
  simp only [Model.price,Model.extent,hc,hg,show Registration.vacuum.word.1 = 0 from rfl,
    pow_zero,Nat.cast_zero,mul_zero,add_zero,mul_one,one_mul]

theorem empty_bound :
    ‖empty M F' u η n‖ ≤ max ‖Report.vacuum F' u η‖ (Real.exp M.loss) := by
  refine Carrier.estimate (empty M F' u η n) (le_max_left ..) ?_ ?_
  · apply le_trans _ (le_max_right ..)
    change ‖M.raw (1/(n:ℝ)) Registration.vacuum‖ ≤ _
    rw [Model.raw,vacuum_price,norm_smul_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (N.norm_dirac_le _)
  change ‖(0:N Graph)‖ ≤ _
  rw [norm_zero]
  exact (Real.exp_pos _).le.trans (le_max_right ..)

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
