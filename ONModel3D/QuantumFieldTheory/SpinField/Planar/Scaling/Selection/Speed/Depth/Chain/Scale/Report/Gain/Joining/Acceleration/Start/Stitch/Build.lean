module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Segment

/-! Evaluate exactly the existing finite cut program. The extra branch entries retain the distribution of its derivative by mark. -/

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
local notation "level" => Fintype.card (Diagram.Branch s)

def build : ℕ → Diagram.Branch s → Branch (Space J) ι
  | 0, _ => 1
  | _+1, .inl i => Branch.leaf (token J (p.1 i))
  | n+1, .inr i =>
    segment b D C L H z (v i) (r.2 i) B (k i) (e i)
      (∏ j ∈ children A F.ratio.val p univ (some (.inr i)), build n j) (s.2.2 i+1)

local notation "buildAt" => build b D C L H F r p v z k e

def program : Branch (Space J) ι :=
  ∏ i ∈ roots A F.ratio.val p univ, buildAt level i

local notation "V" => Source.value L (token J ∘ labels b B r p v z) (Book.key D)

omit [Algebra ℝ J] in
private theorem base_product {β : Type} (d : Finset β) (f : β → Branch (Space J) ι) :
    (∏ i ∈ d, f i).base = ∏ i ∈ d, (f i).base := by
  let m : Branch (Space J) ι →* Space J :=
    { toFun := Branch.base
      map_one' := rfl
      map_mul' _ _ := rfl }
  exact map_prod m _ _

theorem build_base (n : ℕ) (i : Diagram.Branch s) :
    (buildAt n i).base = V ((b.scheme s).build A F.ratio.val p n i) := by
  induction n generalizing i with
  | zero =>
    simp only [Cut.Scheme.build,Source.word,Multiset.map_zero,Multiset.prod_zero]
    rfl
  | succ n ih =>
    cases i with
    | inl i =>
      simp only [Cut.Scheme.build,Cut.Scheme.step,Source.word,Multiset.map_singleton,
        Multiset.prod_singleton]
      rfl
    | inr i =>
      rw [build,segment_base,Cut.Scheme.build,Cut.Scheme.step,wall,Source.merge]
      rw [base_product]
      simp only [ih]

theorem program_base :
    (program b D C L H F r p v z k e).base = V ((b.scheme s).program A F.ratio.val p) := by
  rw [program,Cut.Scheme.program,Cut.Scheme.branch,Source.merge]
  exact (base_product _ _).trans
    (prod_congr rfl fun i _ => build_base b D C L H F r p v z k e level i)

variable {b D C L H F r p v z k e}

theorem build_complete {t : Finset ι} (he : ∀ i j, j ≤ s.2.2 i → e i j ∈ t)
    (n : ℕ) (i : Diagram.Branch s) : (buildAt n i).Complete t := by
  induction n generalizing i with
  | zero => exact Branch.leaf_complete 1 t
  | succ n ih =>
    cases i with
    | inl i => exact Branch.leaf_complete _ _
    | inr i =>
      rw [build]
      exact segment_complete _ _ _ _ (fun j hj => he i j (Nat.le_of_lt_succ hj))
        (Branch.prod_complete fun j _ => ih j)

theorem program_complete {t : Finset ι} (he : ∀ i j, j ≤ s.2.2 i → e i j ∈ t) :
    (program b D C L H F r p v z k e).Complete t :=
  Branch.prod_complete fun i _ => build_complete he level i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
