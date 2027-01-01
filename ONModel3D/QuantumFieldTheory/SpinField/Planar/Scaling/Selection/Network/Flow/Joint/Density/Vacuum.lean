module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Linearity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Matrix

/-! Pair the entire marked inner state with the measured vacuum mode. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Mark
open Mark.Book (sphere)
open Room
open scoped Classical Matrix

namespace Wall

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    {b : Book κ} {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
    {F : Frame κ} {N : Tuning κ} {Z : Family → J}
    {w v O : Family} {g : Sphere} (hf : Fit F) (h : b.Printed L D F Z)
    (he : F.ends = b.ends) (p : Slot.Placement F (1/3))

include he in
theorem vacuum_column (hs : Similar L) (g : Sphere) (i : κ) :
    L (b.front J g i) = Annulus.outputRow F (fun k => L (Mark.word J (F.lowWord k))) i := by
  rw [← b.affine_front,hs,front he,map_sum,Annulus.outputRow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul,smul_eq_mul,Algebra.smul_def]
  rfl

include he hf h p in
theorem vacuum (hs : Similar L) (e : Enclosure F w g) (n : ℕ) :
    Z w = Z (Frame.wrap ((w,g),n)) +
      ∑ j ∈ Finset.range n, ∑ i,
        Annulus.outputRow F (fun k => L (Mark.word J (F.lowWord k))) i *
          (Matrix.of (Book.entry D) *ᵥ Annulus.crown F Z (w,g) j) i := by
  rw [b.state_eq L D h e.proper.legal e.proper.tuned,
    Frame.wrap,outer_state hf h e,outside_state hf h he p e L]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => ?_)
  rw [vacuum_column he hs,Book.apply_entry]
  rfl

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
