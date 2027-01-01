module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Husk
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose scales for a single common lattice before fixing the scalar coordinates and the uniform truncation threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}
variable {N : Tuning κ}
open scoped Topology

structure Margins (F : Frame κ) (N : Tuning κ) : Prop where
  core : N.core = 0
  shell : 32*F.protect ≤ F.period^N.hollow
  margin : 64*F.protect^2*F.period ≤ F.period^N.margin
  pair : 16*F.protect ≤ F.period^N.apart
  fine : 32*F.protect*F.period^N.hollow ≤ F.period^N.fine
  finer : 32*F.protect*F.period^N.hollow ≤ F.period^N.finer
  soft : 32*F.protect*F.ratio.val*F.period^N.hollow ≤ F.period^N.soft
  grid : ∃ S : Finset Volume.Space, Covers S ∧ N.depth = S.card

theorem margins (F : Frame κ) (H : ℕ) :
    ∃ N : Tuning κ, H ≤ N.hollow ∧ N.finer ≠ 0 ∧ F.Soft N ∧ Margins F N := by
  obtain ⟨S,hS⟩ := covers_exists
  have hu := tendsto_pow_atTop_atTop_of_one_lt F.period_gt
  obtain ⟨j,hj,hs,hm,ha⟩ := ((eventually_ge_atTop H).and
    ((hu.eventually_ge_atTop (32*F.protect)).and
    ((hu.eventually_ge_atTop (64*F.protect^2*F.period)).and
    (hu.eventually_ge_atTop (16*F.protect))))).exists
  obtain ⟨i,hi,hf,hl,hh⟩ := ((eventually_gt_atTop 0).and
    ((hu.eventually_ge_atTop (32*F.protect*F.period^j)).and
    ((hu.eventually_ge_atTop (32*F.protect*F.ratio.val*F.period^j)).and
    (hu.eventually_gt_atTop (F.protect^2))))).exists
  refine ⟨⟨0,j,i,i,S.card,j,j,i,0,0⟩,hj,hi.ne',?_,rfl,hs,hm,ha,hf,hf,hl,S,hS,rfl⟩
  change F.protect^2 * (F.period^i)⁻¹ < (F.period^0)⁻¹
  rw [pow_zero,inv_one,← div_eq_mul_inv,div_lt_one (pow_pos F.period_pos _)]
  exact hh

def reduction (F : Frame κ) (N : Tuning κ) := F.period * F.period^N.fine

/-- One simultaneous majorant for the bulk diameter, the shell ratios and the extremal template scales. -/
def extent (F : Frame κ) (N : Tuning κ) :=
  max 2 (max (4 * F.period^N.margin * F.period^N.hollow)
    (max (4 * F.period^N.hollow * F.ratio.val^2)
      (max (4 * F.period^N.soft) (4 * F.ends.unit.val⁻¹))))

theorem extent_two (F : Frame κ) (N : Tuning κ) : 2 ≤ extent F N := le_max_left _ _

theorem reduction_pos (F : Frame κ) (N : Tuning κ) : 0 < reduction F N :=
  mul_pos F.period_pos (pow_pos F.period_pos _)

theorem extent_pos (F : Frame κ) (N : Tuning κ) : 0 < extent F N :=
  zero_lt_two.trans_le (extent_two _ _)

theorem extent_one (F : Frame κ) (N : Tuning κ) : 1 ≤ extent F N :=
  one_le_two.trans (extent_two _ _)

theorem extent_margin (F : Frame κ) (N : Tuning κ) :
    4 * F.period^N.margin * F.period^N.hollow ≤ extent F N :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem extent_far (F : Frame κ) (N : Tuning κ) :
    4 * F.period^N.hollow * F.ratio.val^2 ≤ extent F N :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem extent_soft (F : Frame κ) (N : Tuning κ) : 4 * F.period^N.soft ≤ extent F N :=
  (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem extent_unit (F : Frame κ) (N : Tuning κ) : 4 * F.ends.unit.val⁻¹ ≤ extent F N :=
  (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
