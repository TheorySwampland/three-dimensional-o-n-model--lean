module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Graph

/-! If every original marked sphere misses an insertion, the component is external for its root reading. Its edge variations are retained. -/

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
    {x y : Branch (Space J) ι} {a : J} {h t : Space J}
    {L H P : Space J →ₗ[J] J}

open Speed.Depth.Radial.Magnetic.Word
open Diagram.Forest (children roots IsParent)
variable [Fintype κ] [Algebra ℝ J] (b : Book κ) (D : Module.End J (κ → J))
    (C : Matrix κ κ J) (L H : Space J →ₗ[J] J) (F : Frame κ)
    {s : Diagram.Shape} (r p : Diagram.Data s)
    (v : Diagram.Chain s → Atlas.Space) (z : Atlas.Space)
    (k : Diagram.Chain s → ℕ → Bool) (e : Diagram.Chain s → ℕ → ι)

omit [Fintype κ] [Algebra ℝ J] in
theorem outside_product {β : Type} {A : Finset β} {f : β → Branch (Space J) ι}
    (hf : ∀ j ∈ A, (f j).Outside) : (∏ j ∈ A, f j).Outside := by
  induction A using Finset.induction_on with
  | empty => rw [prod_empty]; exact Branch.leaf_outside 1
  | @insert i A hi ih =>
    rw [prod_insert hi]
    exact (hf _ (mem_insert_self ..)).mul (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem outside_segment (u : Atlas.Space) (q : Sphere) (B : Spacing)
    (k : ℕ → Bool) (e : ℕ → ι) {n : ℕ}
    (hk : ∀ j < n, k j = false) (hx : x.Outside) :
    (segment b D C L H z u q B k e x n).Outside := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [segment,hk n (Nat.lt_succ_self _)]
    exact Wall.outside _ _ (ih fun j hj => hk j (Nat.lt_succ_of_lt hj))

theorem outside_program (hk : ∀ i j, j ≤ s.2.2 i → k i j = false) :
    (program b D C L H F r p v z k e).Outside := by
  have he (n : ℕ) (i : Diagram.Branch s) :
      (build b D C L H F r p v z k e n i).Outside := by
    induction n generalizing i with
    | zero => rw [build]; exact Branch.leaf_outside 1
    | succ n ih =>
      cases i with
      | inl i => rw [build]; exact Branch.leaf_outside _
      | inr i =>
        rw [build]
        exact outside_segment b D C L H z _ _ _ _ _
          (fun j hj => hk i j (Nat.le_of_lt_succ hj))
          (outside_product fun j _ => ih j)
  exact outside_product fun _ _ => he _ _

def Miss (F : Frame κ) (g : Graph) (Y : Atlas.Space) :=
  ∀ i j, j ≤ (form (kinds g.word)).2.2 i → side F g Y i j = false

theorem outside_output {g : Graph} {Y : Atlas.Space} (h : Miss F g Y) :
    (output b D C L H F g z Y).Outside :=
  outside_program b D C L H F _ _ _ z _ _ h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
