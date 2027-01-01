module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Rear

/-! Apply any remaining linear part of a graph. At a cut all the
inner factors are read in the source chart, all the outer factors
in the destination chart. -/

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
    (O : Space J →ₗ[J] J)

def joinAt (n i : ℕ) (x : Space J) (f g : κ → Space J) :=
  ∑ j, (∑ k, Book.entry D j k * induced L z w
    (g k * b.packet (induced L z w) D B q x i)) *
    O (tail b L D B (move z w q) n i (f j))

theorem branch (n i : ℕ) (x : Space J) (f g : κ → Space J) :
    O (tail b L D B (move z w q) n i
      (strips (induced L z w) D f g (b.packet (induced L z w) D B q x i))) =
        joinAt b L D B q (z := z) (w := w) O n i x f g := by
  simp only [joinAt,strips,map_sum,map_smul,smul_eq_mul]

theorem pair (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (n : ℕ)
    (h : ∀ i < n, Clear b w z (Book.sphere B (move z w q) i)) (x : Space J) :
    O (chain b L D B w z q (lift J z w x) n) =
      O (b.packet L D B (move z w q) (lift J z w x) n) +
        ∑ i ∈ range n,
          let s := Book.sphere B (move z w q) i
          let r := Book.sphere B q i
          joinAt b L D B q (z := z) (w := w) O n i x
            (b.front J s) (lift J w z ∘ b.rear J s) -
          joinAt b L D B q (z := z) (w := w) O n i x
            (lift J z w ∘ b.front J r) (b.rear J r) := by
  rw [split_chain b L D B q hz hw n h x,map_add,map_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  rw [cut,map_sub,map_sub,branch,branch]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
