module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Enclosure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Erase

/-! Record the complete exterior recurrences and the sum of the outgoing template observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open QFTInfra.Foundation (Point)
open Module
open scoped Matrix Classical

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]

open Annulus (far wrapped Remote socket outer total)

def RemoteData (F : Frame κ) (N : Tuning κ) (Z : Family → J)
    (I : Family → Point 2 → J) (d : Module.End J (κ → J)) : Prop :=
  (∀ w g, Room.Enclosure F w g → Plain w →
    Remote F N Z I (Matrix.of (Mark.Book.entry d)) (w,g) ∧
    ∀ μ : Dual ℝ J, Summable fun n => μ (far F N I (w,g) n)) ∧
  Annulus.Unit F N Z I (Matrix.of (Mark.Book.entry d)) ∧
  ∀ k μ, Summable fun n => (μ : Dual ℝ J) (total (outer F N n) (I (F.lowWord k)))

namespace Annulus

def whole (F : Frame κ) (N : Tuning κ) (I : Family → Point 2 → J) (t : Hulled) :=
  sumOf (far F N I t)

def outerSum (F : Frame κ) (N : Tuning κ) (I : Family → Point 2 → J) (k : Fin F.ends.count) :=
  sumOf (fun n => total (outer F N n) (I (F.lowWord k)))

variable [FiniteDimensional ℝ J]
    {F : Frame κ} {N : Tuning κ} {I : Family → Point 2 → J}
    {Z : Family → J} {d : Module.End J (κ → J)}
    (g : RemoteData F N Z I d)

include g in
theorem output_sum (i : κ) :
    Sums (fun n => output F N I n i) (outputRow F (outerSum F N I) i) :=
  Sums.weighted (fun k => sumOf_spec (g.2.2 k)) (F.ends.right i)

end Annulus

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
