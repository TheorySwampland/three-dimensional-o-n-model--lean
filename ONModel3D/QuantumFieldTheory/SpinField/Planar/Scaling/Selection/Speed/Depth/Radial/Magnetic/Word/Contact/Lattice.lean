module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Actual

/-! Construct the realized ordinary and inverse factors at the
true physical scale. The two sign normalizations and all templates
use the selected leg unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Critical NonGaussian Network Filter MeasureTheory
open Network.Flow.Mark (Book)
open Network.Eliminate (low sampleMesh)
open Network.Diagram (Chain)
open Cut.Lattice (Covered)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {ν : Collision.State} {Q : FieldLaw 2} {z : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (b : Book κ)
    [FiniteDimensional ℝ (low Q b.base z)] (e : OrthonormalBasis κ ℝ (low Q b.base z))
    (R : Spacing) {B : ℕ} {T M C β τ s₀ ℓ : ℝ}
    {t : F.Tone}

def reading (B : ℕ) (F : Flow.Frame κ) (T : ℝ) :=
  Tree.atTone hν e (Short.inner hν R b.unit b.base b.left)
    (Short.outer hν R b.unit b.base b.right) R T F.protect B F

set_option maxHeartbeats 1100000 in
theorem realization (hF : F.ratio.val = (B:ℝ))
    (hx : Tree.Fits R T F.protect B (Tree.drawing t.val.val))
    (hc : ∀ i : Chain (form t), ∀ j < (form t).2.2 i+1,
      Covered R b.left (Cut.Lattice.wall R T B (Tree.drawing t.val.val) i j))
    (he : ∀ i : Chain (form t), ∀ j < (form t).2.2 i+1,
      let r := Cut.Lattice.wall R T B (Tree.drawing t.val.val) i j
      Height.Effective e ν M C τ B r (Short.inner hν R b.unit b.base b.left r)
        (Short.outer hν R b.unit b.base b.right r)) :
    ∃ u : Realization b t, u.value = reading hν b e R B F T t ∧
      u.point = Short.raw hν b.unit R T B (Tree.drawing t.val.val) := by
  let x := Tree.drawing t.val.val
  let f := Short.field hν R b.unit T B x
  let g := Short.inverseAt hν b.unit e b.left b.right R T B x
  let r := Short.raw hν b.unit R T B x
  have h (i : Chain (form t)) (j : ℕ) (hj : j < (form t).2.2 i+1) :=
    Short.paid hν b.unit e b.left b.right i j (hc i j hj) (he i j hj)
  let u : Realization b t :=
    ⟨r,g,fun i j hj => ⟨(h i j hj).1,(h i j hj).2⟩⟩
  refine ⟨u,?_,rfl⟩
  have hf : assign (t := t) r g = Cut.Lattice.factors ν f g := by
    funext a
    cases a <;> rfl
  change (code b t).finish (RingHom.id ℝ) (assign (t := t) r g) = _
  rw [hf]
  refine (congrArg (fun a : ℝ => ((b.scheme (form t)).program F.protect a x).finish
    (RingHom.id ℝ) (Cut.Lattice.factors ν f g)) hF).trans ?_
  exact Short.actual_eq hν b.unit e b.left b.right hx hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
