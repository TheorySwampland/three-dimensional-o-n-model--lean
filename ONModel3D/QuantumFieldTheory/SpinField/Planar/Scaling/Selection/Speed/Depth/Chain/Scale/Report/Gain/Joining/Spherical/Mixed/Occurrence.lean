module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Allowed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Actual

/-! Apply the paired cut formula to a particular indexed chain.
The protected ball is checked in the common chart and the emitted
endpoints retain the occurrence's original pole. -/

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

open QFTInfra.Foundation (radius)

theorem occurrence (g : Graph) (w : Atlas.Space) (hw : ‖w‖ = 1)
    (hb : 1 ≤ B.val) (i : Fin g.word.1) (n : ℕ)
    (ha : g.word.2 i = .inr (q.1,q.2,n))
    (hy : ∀ y, QFTInfra.Foundation.radius (y - ((g.place w).2 i).center) ≤ 4 * ((g.place w).2 i).last B.val →
      y ∈ Atlas.openDomain w (g.pole i)) (x : Space J) (O : Space J →ₗ[J] J) :
    let z := g.pole i
    O (chain b L D B w z q (lift J z w x) (n+1)) =
      O (b.packet L D B (move z w q) (lift J z w x) (n+1)) +
        ∑ j ∈ range (n+1),
          let s := Book.sphere B (move z w q) j
          let r := Book.sphere B q j
          joinAt b L D B q (z := z) (w := w) O (n+1) j x
            (b.front J s) (lift J w z ∘ b.rear J s) -
          joinAt b L D B q (z := z) (w := w) O (n+1) j x
            (lift J z w ∘ b.front J r) (b.rear J r) := by
  have h : usable w (g.pole i) (move (g.pole i) w q) B n := by
    unfold Graph.place at hy
    simp only [ha] at hy
    exact hy
  exact pair b L D B q O (g.unit i) hw (n+1) (clear b B _ hb h) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
