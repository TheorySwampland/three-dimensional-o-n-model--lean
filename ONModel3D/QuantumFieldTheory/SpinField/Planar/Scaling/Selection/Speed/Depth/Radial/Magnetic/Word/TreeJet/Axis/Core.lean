module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Ready
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep the actual gate together with all valid effective cuts, their covering and their minimum lattice radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Axis

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology



open Critical NonGaussian Network Filter MeasureTheory
open Network.Flow.Mark (Book)
open Network.Eliminate (low sampleMesh)
open Network.Diagram (Chain)
open Cut.Lattice (Covered)
open Magnetic.Word.Geometry (scene)
open Meet.Weight (actual threshold)
variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {ν : Collision.State} {Q : FieldLaw 2} {z : ℝ}
    {hν : IsFreeBoundaryState betaChi ν} {b : Book κ}
    [FiniteDimensional ℝ (low Q b.base z)] {e : OrthonormalBasis κ ℝ (low Q b.base z)}
    {R : Spacing} {B n₀ : ℕ} {T M C₀ β τ s₀ ℓ : ℝ}
    {t : F.Tone}

structure Core (hν : IsFreeBoundaryState betaChi ν) (b : Book κ)
    [FiniteDimensional ℝ (low Q b.base z)] (e : OrthonormalBasis κ ℝ (low Q b.base z))
    (R : Spacing) (B : ℕ) (T : ℝ) (t : F.Tone) (M C₀ τ : ℝ) (n₀ : ℕ) : Prop where
  ratio : F.ratio.val = (B:ℝ)
  fits : Tree.Fits R T F.protect B (scene t)
  covered : ∀ i : Chain (Contact.form t), ∀ j < (Contact.form t).2.2 i+1,
    Covered R b.left (Cut.Lattice.wall R T B (scene t) i j)
  effective : ∀ i : Chain (Contact.form t), ∀ j < (Contact.form t).2.2 i+1,
    let n := Cut.Lattice.wall R T B (scene t) i j
    Height.Effective e ν M C₀ τ B n (Short.inner hν R b.unit b.base b.left n)
      (Short.outer hν R b.unit b.base b.right n)
  large : ∀ i : Chain (Contact.form t), ∀ j < (Contact.form t).2.2 i+1,
    n₀ ≤ Cut.Lattice.wall R T B (scene t) i j

variable (h : Core hν b e R B T t M C₀ τ n₀)

def Core.realization (h : Core hν b e R B T t M C₀ τ n₀) : Contact.Realization b t where
  point := Short.raw hν b.unit R T B (scene t)
  gate := Short.inverseAt hν b.unit e b.left b.right R T B (scene t)
  exact i j hj := by
    have hp := Short.paid hν b.unit e b.left b.right i j
      (h.covered i j hj) (h.effective i j hj)
    exact ⟨hp.1,hp.2⟩

theorem Core.point :
    h.realization.point = Short.raw hν b.unit R T B (scene t) := rfl

theorem Core.gate :
    h.realization.gate = Short.inverseAt hν b.unit e b.left b.right R T B (scene t) := rfl

set_option maxHeartbeats 1100000 in
theorem Core.reading :
    h.realization.value = Contact.reading hν b e R B F T t := by
  let f := Short.field hν R b.unit T B (scene t)
  let g := Short.inverseAt hν b.unit e b.left b.right R T B (scene t)
  have hf : Contact.assign (t := t) h.realization.point h.realization.gate =
      Cut.Lattice.factors ν f g := by
    funext a
    cases a <;> rfl
  change (Contact.code b t).finish (RingHom.id ℝ)
    (Contact.assign (t := t) h.realization.point h.realization.gate) = _
  rw [hf]
  refine (congrArg (fun a : ℝ => ((b.scheme (Contact.form t)).program F.protect a (scene t)).finish
    (RingHom.id ℝ) (Cut.Lattice.factors ν f g)) h.ratio).trans ?_
  exact Short.actual_eq hν b.unit e b.left b.right h.fits h.covered

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Axis
end
