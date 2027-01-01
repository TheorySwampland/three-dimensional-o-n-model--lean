module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Build

/-! The physical order fixes all children at every generation. The induction transports the original marked program with its unchanged cut labels and side tests. -/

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

local notation "A" => F.protect
local notation "B" => F.ratio
local notation "buildAt" => build b D C L H F r p v z k e
local notation "level" => Fintype.card (Diagram.Branch s)

theorem order_children {a b : ℝ} {p p' : Diagram.Data s}
    (ho : Borel.order a b p = Borel.order a b p') (i : Option (Diagram.Branch s)) :
    children a b p univ i = children a b p' univ i := by
  have hm (j k) : Diagram.BranchInside a b p j k ↔ Diagram.BranchInside a b p' j k := by
    have hh := congrFun (congrFun ho j) k
    by_cases hx : Diagram.BranchInside a b p j k
    · simpa [Borel.order,hx] using hh
    simpa [Borel.order,hx] using hh
  ext j
  cases i <;> simp only [Diagram.Forest.mem_children,IsParent,hm]

variable {r p v z C L H} {p' : Diagram.Data s} {C' : Matrix κ κ J}

theorem program_match (hz : ‖z‖ = 1) (hr : Agreement z w a L H P C C')
    (hu : ∀ i, ‖v i‖ = 1)
    (hl : ∀ i, Carries z w (token J (p.1 i)) (token J (p'.1 i)))
    (ht : ∀ i, usable (v i) z (r.2 i) F.ratio (s.2.2 i))
    (ht' : ∀ i, usable (v i) w (r.2 i) F.ratio (s.2.2 i))
    (ho : Borel.order F.protect F.ratio.val p = Borel.order F.protect F.ratio.val p') :
    Matched z w a (program b D C L H F r p v z k e)
      (program b D C' L P F r p' v w k e) := by
  have h (n : ℕ) (i : Diagram.Branch s) :
      Matched z w a (buildAt n i) (build b D C' L P F r p' v w k e n i) := by
    induction n generalizing i with
    | zero => exact Matched.one
    | succ n ih =>
      cases i with
      | inl i => exact Matched.leaf (hl i)
      | inr i =>
        rw [build,build,order_children ho]
        exact segment_match b D _ _ hr (hu i) hz F.ratio_ge (ht i) (ht' i)
          (Matched.prod fun j _ => ih j) le_rfl
  rw [program,program,roots,roots,order_children ho]
  exact Matched.prod fun i _ => h level i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
