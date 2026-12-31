module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Region

/-! A position and its graph are translated together. Composition is
literal, including for a translation back to the original support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration
open Acceleration.Support (Fiber slide measurable_slide)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y Z : Finset Site}
  {η θ : Wide} {x y z : Site}

open Stress.Fixed.Construction.Mesh.Root (embed)
open Letter.Period.Magnetic

namespace Bare

theorem back (e : Register.shift z X = Y) : Register.shift (-z) Y = X := by
  rw [← e, Register.shift_cancel]

theorem slide_comp (e : Register.shift x X = Y) (f : Register.shift y Y = Z)
    (g : Register.shift z X = Z) (h : y + x = z) (w : Fiber F u r X) :
    slide f (slide e w) = slide g w := by
  subst z
  exact Subtype.ext (Bundle.translate_lattice r y x w.val)

theorem slide_back (e : Register.shift z X = Y) (w : Fiber F u r X) :
    slide (back e) (slide e w) = w := by
  apply Subtype.ext
  change Placement.translate (r • embed (-z)) (Placement.translate (r • embed z) w.val) = _
  rw [map_neg, smul_neg]
  exact Acceleration.Bundle.shift_cancel _ _

def position (e : Register.shift z X = Y) (p : Site × Fiber F u r X) :
    Site × Fiber F u r Y :=
  (z + p.1, slide e p.2)

theorem measurable_position (e : Register.shift z X = Y) :
    Measurable (position (F := F) (u := u) (r := r) e) :=
  ((measurable_of_countable (fun x : Site => z + x)).comp measurable_fst).prodMk
    ((measurable_slide e).comp measurable_snd)

theorem position_comp (e : Register.shift x X = Y) (f : Register.shift y Y = Z)
    (g : Register.shift z X = Z) (h : y + x = z) (p : Site × Fiber F u r X) :
    position f (position e p) = position g p := by
  refine Prod.ext ?_ (slide_comp e f g h p.2)
  exact (add_assoc _ _ _).symm.trans (congrArg (· + p.1) h)

theorem track_position (e : Register.shift z X = Y) (U : Finset Site)
    (p : Site × Fiber F u r X) :
    (track (Register.shift z U) (position e p)).1 = Register.shift z (track U p).1 := by
  subst Y
  simp only [track, position, Register.add_mem]
  split
  · exact (Carrier.Balance.move_insert _ _ _).symm
  · rfl

end Bare

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
