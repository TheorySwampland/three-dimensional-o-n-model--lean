module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Weight

/-! Cut the printed words against an arbitrary insertion at the opposite end. -/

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


include he hf h p in
theorem inside_read (ha : Ample F N F.bound) (hc : ClearAt F O g) (hp : Plain O)
    (c : Fin 2) (x : Space J) (n : ℕ) :
    view L O x = view L O (b.packet L D F.ratio (F.sink n g) x n) +
      ∑ j ∈ Finset.range n, ∑ i,
        (∑ k, F.ends.right i k • Z (F.stem N k ((O,g,c),j))) *
          D (fun k => L (b.rear J (F.sink (j+1) g) k * x)) i := by
  simpa only [stems hf h he p ha hc hp c] using close b L D F (view L O) x g n

include he hf h p in
theorem outside_read (e : Enclosure F w g) (hp : Plain w) (R : Space J →ₗ[J] J) (n : ℕ) :
    R (Mark.word J w) = R (b.packet L D F.ratio g (Mark.word J w) n) +
      ∑ j ∈ Finset.range n, ∑ i,
        R (b.front J (sphere F.ratio g j) i) * D (Annulus.crown F Z (w,g) j) i := by
  have he' (j) : (fun k => L (b.rear J (sphere F.ratio g j) k *
      b.packet L D F.ratio g (Mark.word J w) j)) = Annulus.crown F Z (w,g) j :=
    funext fun i => crowns hf h he p e hp i j
  rw [remote b L D F R (Mark.word J w) g n]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [he' j]

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
