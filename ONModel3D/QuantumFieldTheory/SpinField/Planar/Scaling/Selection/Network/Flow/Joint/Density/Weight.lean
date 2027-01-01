module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Telescope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Annulus

/-! Contract both printed ends with their actual frame weights. -/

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
theorem front (g : Sphere) (i : κ) :
    b.front J g i = ∑ k, algebraMap ℝ J (F.ends.right i k) •
      Mark.word J ((F.ends.inner k).at F.ends.unit g) := by
  rw [he,b.front_eq]

include he in
theorem rear (g : Sphere) (i : κ) :
    b.rear J g i = ∑ k, algebraMap ℝ J (F.ends.left i k) •
      Mark.word J ((F.ends.outer k).at F.ends.unit g) := by
  rw [he,b.rear_eq]

include he hf h p in
theorem stems (ha : Ample F N F.bound) (hc : ClearAt F O g) (hp : Plain O)
    (c : Fin 2) (i : κ) (n : ℕ) :
    view L O (b.packet L D F.ratio (F.sink n g) (b.front J (F.sink (n+1) g) i) n) =
      ∑ k, F.ends.right i k • Z (F.stem N k ((O,g,c),n)) := by
  rw [← sequence_apply b L D F,front he,map_sum,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul,map_smul,smul_eq_mul,sequence_apply,stem hf h ha p hc hp,Algebra.smul_def]

include he hf h p in
theorem crowns (e : Enclosure F w g) (hp : Plain w) (i : κ) (n : ℕ) :
    L (b.rear J (sphere F.ratio g n) i * b.packet L D F.ratio g (Mark.word J w) n) =
      Annulus.crown F Z (w,g) n i := by
  rw [rear he,Finset.sum_mul,map_sum,Annulus.crown]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc,map_smul,smul_eq_mul,crown hf h p e hp,Algebra.smul_def]

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
