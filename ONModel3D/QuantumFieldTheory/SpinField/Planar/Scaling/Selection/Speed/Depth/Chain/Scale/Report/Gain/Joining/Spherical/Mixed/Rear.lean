module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Wall

/-! For each printed rear endpoint avoid the returning pole. This
uses its actual finite support, including repeated legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Speed.Depth.Radial.Magnetic.Word
variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
  (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
  (B : Spacing) (q : Sphere)

variable {z w : Atlas.Space}

def Clear (b : Book κ) (w z : Atlas.Space) (q : Sphere) :=
  ∀ k, ∀ a : (b.outer k).support, ∀ i,
    (((Network.Flow.Pattern.inverted a.val).at b.unit q).2 i).pin.1 ∈ Atlas.openDomain w z

omit [Fintype κ] in
theorem inverse_rear (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (h : Clear b w z q) (k : κ) :
    lift J z w (lift J w z (b.rear J q k)) = b.rear J q k := by
  rw [Book.rear,map_sum,map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_smul,map_smul,inverse_word J hw hz (h k a)]

theorem split_chain (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (n : ℕ)
    (h : ∀ i < n, Clear b w z (Book.sphere B (move z w q) i)) (x : Space J) :
    chain b L D B w z q (lift J z w x) n =
      b.packet L D B (move z w q) (lift J z w x) n +
        ∑ i ∈ range n, tail b L D B (move z w q) n i (cut b L D B q z w x i) := by
  rw [chain_apply,packet_change b L D B q z w]
  refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
  rw [cut_eq b L D B q z w x i (inverse_rear b _ hz hw (h i (mem_range.mp hi)))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
