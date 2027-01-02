module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Gram.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Original
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Pinned
import Mathlib.Tactic.Abel

/-! Translate the full finite registration to the allowed old origin. Each lattice coordinate is rounded only after subtraction of that origin, so the old point and the new arm keep the same displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Seed

open Critical Network Network.Flow Finset
open WordJet (Direction testNorm)
open Flow.Mark (Book Space Leg token placeLeg)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Matrix Topology

variable {κ A X : Type} [Fintype κ] [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m n j s d k : ℕ} {F : Frame κ} {t : F.Tone} {b : Book κ} {g q : Sphere} {z : Point 2}
    {K : Reference.Channel (width m) A} {S : Finset Site} {w : Multiset Leg}
    {mark : Fin 2 → A → ℝ} {U : ℤ → Reference.Expansion ℕ A X}
    {x y : X} {c : Site} {r : Spacing}

def offset (t : F.Tone) (g : Sphere) : Sphere :=
  (Limb.origin t - g.1,Frame.unit.2)

def center (t : F.Tone) (g : Sphere) (z : Point 2) :=
  (offset t g).1 + z

omit [Fintype κ] in
theorem offset_leg (t : F.Tone) (g : Sphere) (l : Leg) :
    placeLeg (offset t g) l = Limb.shift (offset t g).1 l := by
  refine Prod.ext ?_ (Prod.ext (Subtype.ext ?_) rfl)
  · change (offset t g).1 + (1:ℝ) • l.1 = (offset t g).1 + l.1
    rw [one_smul]
  change (1:ℝ)*l.2.1.val = l.2.1.val
  rw [one_mul]

omit [Fintype κ] in
theorem position (t : F.Tone) (g : Sphere) (z : Point 2) :
    center t g z - Limb.origin t = z - g.1 := by
  rw [center,offset]
  dsimp only
  abel

omit [Fintype κ] in
theorem mark_eq (t : F.Tone) (g : Sphere) (a : Spacing) (l : Leg) :
    Limb.lattice a (Limb.origin t) (placeLeg (offset t g) l) =
      Limb.lattice a g.1 l := by
  rw [offset_leg,Limb.lattice,Limb.lattice]
  exact congrArg (fun z => (Collision.cell a z,⌊l.2.1.val/a.val⌋₊,l.2.2))
    (position t g l.1)

omit [Fintype κ] in
theorem distance (t : F.Tone) (g : Sphere) (l : Leg) (z : Point 2) :
    (placeLeg (offset t g) l).1 - center t g z = l.1-z := by
  rw [offset_leg]
  exact add_sub_add_left_eq_sub ..

omit [Fintype κ] in
theorem located (t : F.Tone) (g : Sphere) (q : Sphere) :
    Gram.position (offset t g) q = (center t g q.1,q.2) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · change (offset t g).1 + (1:ℝ) • q.1 = (offset t g).1 + q.1
    rw [one_smul]
  change (1:ℝ)*q.2.val = _
  rw [one_mul]

omit [Fintype κ] in
theorem composed (t : F.Tone) (g q : Sphere) (L : Space Direction →ₗ[Direction] Direction) :
    Gram.localize (Gram.localize L (offset t g)) q =
      Gram.localize L (center t g q.1,q.2) := by
  refine LinearMap.ext fun X => ?_
  rw [Gram.localize_apply,Gram.localize_apply,Gram.compose,located,Gram.localize_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Seed
end
