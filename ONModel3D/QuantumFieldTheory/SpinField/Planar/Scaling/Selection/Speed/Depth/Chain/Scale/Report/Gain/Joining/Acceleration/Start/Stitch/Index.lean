module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Branch

/-! Read the marked slots after changing the pole. Only item indices are relabelled. Hits and all radii are still taken in the original charts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch

open Finset Network Network.Flow Network.Flow.Mark
open Letter.Period.Magnetic.Insertion.Tree (Branch Wall Template)
open Spherical Spherical.Mixed
open Spherical.Mixed.Magnetic (Carries Compatible allowed)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

variable {κ J ι : Type} [CommRing J] {z w u : Atlas.Space}
    {x : Branch (Space J) ι} {a : J} {h t : Space J}
    {L H P : Space J →ₗ[J] J}

open Speed.Depth.Radial.Magnetic.Word
open Network.Flow.Room (markSet)
open Letter.Period.Magnetic.Insertion.Tree.Route (packet hit physical sample mark_injective)
variable [Fintype κ] [Algebra ℝ J] (b : Book κ) (D : Module.End J (κ → J))
    (C : Matrix κ κ J) (L H : Space J →ₗ[J] J) (F : Frame κ)

    (w Y : Atlas.Space) (g : Graph) (f : ℕ → ι)
    (hf : Fit F) (hg : Legal F.protect F.ratio.val (g.place w).2)

local notation "σ" => form (kinds (g.place w))
local notation "p₀" => Tree.data (g.place w)
local notation "r₀" => Graph.initial g w

def nativeSide (z Y : Atlas.Space) (B : Spacing) (q : Sphere) (j : ℕ) :=
  if Y = -z then false else hit (Atlas.coord z Y) (Book.sphere B q j)

def slots (f : ℕ → ι) (i j : ℕ) := f (Nat.pair i j)

def site (z : Atlas.Space) (index : ℕ → ι) : Item → Branch (Space J) ι → Branch (Space J) ι
  | .inl a, x => Branch.leaf (token J (Mixed.leg z w a)) * x
  | .inr q, x => segment b D C L H w z (q.1,q.2.1) F.ratio
      (nativeSide z Y F.ratio (q.1,q.2.1)) index x (q.2.2+1)

def redraw : Item → Branch (Space J) ι → Branch (Space J) ι :=
  Function.extend (g.place w).2
    (fun i => site b D C L H F w Y (g.pole i) (slots f i.val) (g.word.2 i))
    (fun _ => id)

def indexed (p : Fin g.word.1 → ℕ) :=
  let z := fun i => g.pole (pick (chained p) i)
  let r := draw p g.word.2
  program b D C L H F r (draw p (g.place w).2) z w
    (fun i => nativeSide (z i) Y F.ratio (r.2 i))
    (fun i => slots f (pick (chained p) i).val)

theorem indexed_eq :
    gather (markSet g.word) f (output b D C L H F g w Y) =
      indexed b D C L H F w Y g f (kinds (g.place w)) := by
  rw [gather_output,g.same_kinds]
  rfl

include hf hg in
theorem rewrite_slot (i : Fin g.word.1) (x : Branch (Space J) ι) :
    redraw b D C L H F w Y g f ((g.place w).2 i) x =
      site b D C L H F w Y (g.pole i) (slots f i.val) (g.word.2 i) x := by
  erw [redraw,(Tree.injective hf.one F.ratio_ge hg).extend_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
