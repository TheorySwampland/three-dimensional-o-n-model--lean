module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Radius
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! The old center stays fixed. Its point unit has the additional soft offset, and the relative time decreases once for every intervening wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (packet erase)
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ)

variable (N : Tuning κ) (g : Sphere)

theorem sink_move (n : ℕ) :
    F.sink n g = resize (F.tone (-((F.long*n:ℕ):ℤ))) g := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change F.ratio.val^(-(n:ℤ)) * g.2.val = F.period^(-((F.long*n:ℕ):ℤ)) * g.2.val
  rw [zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,pow_mul]
  rfl

theorem octave (n : ℕ) :
    F.octave (F.sink n g).2.val = F.octave g.2.val - ((F.long*n:ℕ):ℤ) := by
  rw [sink_move,sub_eq_add_neg,add_comm]
  exact Time.octave_scale F _ _

def phase := F.octave g.2.val - (N.soft:ℤ) - F.octave F.ends.unit.val

theorem phase_at (n : ℕ) :
    phase F N (F.sink n g) = phase F N g - ((F.long*n:ℕ):ℤ) := by
  rw [phase,phase,octave]
  abel

theorem point_size (hp : Flow.Slot.Placement F (1/3))
    (hq : ∃ i : ℤ, g.2.val = F.period^i) :
    F.period^phase F N g * F.ends.unit.val =
      (resize (F.finer N.soft) g).2.val := by
  obtain ⟨i,hi⟩ := hq
  obtain ⟨j,hj⟩ := hp.lattice
  rw [phase,zpow_sub₀ F.period_pos.ne',zpow_sub₀ F.period_pos.ne',
    Flow.Slot.tuned_of_power F hi,Flow.Slot.tuned_of_power F hj,zpow_natCast,
    div_mul_cancel₀ _ F.ends.unit.property.ne',div_eq_inv_mul]
  rfl

theorem time_shift (a : ℤ) (j m : ℕ) :
    F.period ^ ((j:ℤ) + a - (m:ℤ)) * F.ends.unit.val =
      F.period ^ ((j:ℤ) + a) * ((F.finer m).val * F.ends.unit.val) := by
  rw [zpow_sub₀ F.period_pos.ne',zpow_natCast,div_eq_mul_inv,mul_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end
