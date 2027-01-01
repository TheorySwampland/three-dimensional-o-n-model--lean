module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Gather
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Graph

/-! The mixed forest traversal commutes with finite regrouping by the physical seam labels. -/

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
    {x y : Branch (Space J) ι} {a : J} {h : Space J}
    {L H P : Space J →ₗ[J] J}

open Speed.Depth.Radial.Magnetic.Word
open Diagram.Forest (children roots IsParent subtree)
open Network.Flow.Room (markSet)
variable [Fintype κ] [Algebra ℝ J] (b : Book κ) (D : Module.End J (κ → J))
    (C : Matrix κ κ J) (L H : Space J →ₗ[J] J) (F : Frame κ)
    {s : Diagram.Shape} (r p : Diagram.Data s)
    (v : Diagram.Chain s → Atlas.Space) (z : Atlas.Space)
    (k : Diagram.Chain s → ℕ → Bool) (e : Diagram.Chain s → ℕ → ι)
    {β : Type} (t : Finset ι) (f : ι → β)

theorem gather_segment (u : Atlas.Space) (q : Sphere) (B : Spacing)
    (k : ℕ → Bool) (e : ℕ → ι) (x : Branch (Space J) ι) {n : ℕ}
    (he : ∀ j < n, e j ∈ t) :
    gather t f (segment b D C L H z u q B k e x n) =
      segment b D C L H z u q B k (f ∘ e) (gather t f x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [segment,segment,gather_pass t f _ _ (he n (Nat.lt_succ_self n)),
      ih (fun j hj => he j (Nat.lt_succ_of_lt hj))]
    rfl

local notation "R₀" => build b D C L H F r p v z k
local notation "P₀" => program b D C L H F r p v z k

theorem gather_build (he : ∀ i j, j ≤ s.2.2 i → e i j ∈ t)
    (n : ℕ) (i : Diagram.Branch s) :
    gather t f (R₀ e n i) = R₀ (fun i => f ∘ e i) n i := by
  induction n generalizing i with
  | zero =>
    simp only [build,map_one]
  | succ n ih =>
    cases i with
    | inl i => rw [build,build,gather_leaf]
    | inr i =>
      rw [build,build,gather_segment b D C L H z t f _ _ _ _ _ _
        (fun j hj => he i j (Nat.le_of_lt_succ hj)),map_prod]
      simp only [ih]

theorem gather_program (he : ∀ i j, j ≤ s.2.2 i → e i j ∈ t) :
    gather t f (P₀ e) = P₀ (fun i => f ∘ e i) := by
  rw [program,program,map_prod]
  exact prod_congr rfl fun i _ => gather_build b D C L H F r p v z k e t f he _ i

theorem gather_output (g : Graph) (Y : Atlas.Space) (f : ℕ → β) :
    gather (markSet g.word) f (output b D C L H F g z Y) =
      program b D C L H F (draw (kinds g.word) g.word.2)
        (draw (kinds g.word) (g.place z).2) (chartOf g) z
        (side F g Y) (fun i => f ∘ number g i) :=
  gather_program b D C L H F _ _ _ z _ _ _ f (number_mem g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
