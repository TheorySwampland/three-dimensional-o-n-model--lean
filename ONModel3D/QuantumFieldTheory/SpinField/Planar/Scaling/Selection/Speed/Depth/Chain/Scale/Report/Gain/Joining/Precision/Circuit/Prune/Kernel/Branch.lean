module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Kernel.Word

/-! The actual branch, its children and every partial packet are computed with the same book. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer

open Critical Reference MeasureTheory Filter Finset
open Network Network.Flow
open Network.Flow.Mark (Book Leg token)
open QFTInfra.Foundation (Point radius)
open Chain.Scale.Report.Gain.Joining
open Depth.Radial.Magnetic.Word
open Network.Diagram (Shape Chain Branch)
open Diagram.Forest (children)
open Product (clearance clearance_spec aperture aperture_bounds aperture_pos)
open scoped Topology Classical

variable {κ : Type} [Fintype κ] {s : Shape} (b : Book κ) (F : Frame κ)
    (L : Mark.Space ℝ →ₗ[ℝ] ℝ) (D : Module.End ℝ (κ → ℝ)) (x : Diagram.Data s)
local notation "Λ" => b.labels F.ratio x
local notation "ε₀" => clearance b
local notation "a₀" => aperture b
local notation "Γ" => children F.protect F.ratio.val x univ
local notation "ℬ" => Cut.Scheme.branch (b.scheme s) F.protect F.ratio.val x

def branch (j : Branch s) : Mark.Space ℝ :=
  Mark.Source.value L (token ℝ ∘ (Λ)) (Book.key D) ((ℬ) j)

def stage (i : Chain s) (n : ℕ) : Mark.Space ℝ :=
  b.packet L D F.ratio (x.2 i)
    (∏ j ∈ (Γ) (some (.inr i)), branch b F L D x j) n

theorem stage_eq (i : Chain s) (n : ℕ) :
    stage b F L D x i n =
      Mark.Source.value L (token ℝ ∘ (Λ)) (Book.key D)
        (Cut.Wall.packet ((b.scheme s).wall i)
          (Cut.Scheme.merge ((Γ) (some (.inr i))) (ℬ)) n) := by
  rw [b.packet_wall L D F.ratio x (fun _ => rfl),Mark.Source.merge]
  rfl

theorem stage_zero (i : Chain s) :
    stage b F L D x i 0 =
      ∏ j ∈ (Γ) (some (.inr i)), branch b F L D x j := rfl

variable {F x}

theorem branch_leg (ha : Fit F) (x : Diagram.Data s) (i : Diagram.Leg s) :
    branch b F L D x (.inl i) = token ℝ (x.1 i) := by
  have hA := one_lt_two.trans_le (Book.bound ha)
  rw [branch,congrFun ((b.scheme s).branch_eq hA ha.ratio x),
    Cut.Scheme.step,Mark.Source.word,Multiset.map_singleton,Multiset.prod_singleton]
  rfl

theorem branch_chain (ha : Fit F) (x : Diagram.Data s) (i : Chain s) :
    branch b F L D x (.inr i) = stage b F L D x i (s.2.2 i+1) := by
  have hA := one_lt_two.trans_le (Book.bound ha)
  rw [stage_eq,branch,congrFun ((b.scheme s).branch_eq hA ha.ratio x),Cut.Scheme.step]

theorem branch_pieces (ha : Fit F) (hx : Diagram.Valid F.protect F.ratio.val x)
    (j : Branch s) :
    branch b F L D x j ∈ pieces (a₀) (contained (a₀) (Diagram.center x (Diagram.first j))
      (Diagram.size F.ratio.val x (Diagram.last j))) := by
  have hg := (clearance_spec b).branch b.base hx (Book.bound ha) ha.ratio b.small j
  exact guarded_pieces L D hg (fun _ h => label_inside h)

theorem stage_pieces (ha : Fit F) (hx : Diagram.Valid F.protect F.ratio.val x)
    (i : Chain s) {n : ℕ} (hn : n ≤ s.2.2 i) :
    stage b F L D x i (n+1) ∈ pieces (a₀)
      (contained (a₀) (x.2 i).1 (Geometry.scale F.ratio.val x i n / 2)) := by
  have hm := clearance_spec b
  have hg := hm.packet b.base F.ratio_ge b.small i n hn (Book.guard_children hm ha hx i)
  rw [stage_eq]
  exact guarded_pieces L D hg (fun _ h => label_inside h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
