module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Kernel.Reach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Each front pin has enough room for its protected tube and reaches the center of its birth chain. -/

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
open Network.Diagram (center first last size positive)
open Product (probeSize guardedLayout Spot gapSpot gapSpacing guardRadius)
open Precision.Forest (Control)
variable {L₀ C K ρ γ T : ℝ} {R : Spot → Prop}

def frontLabel (i : Chain s) (n : ℕ) (w : Eliminate.Label b.lo b.hi) (u : Fin w.val.length) : Leg :=
  b.labels F.ratio x (.inr (i,n,w.val.point u,w.val.label u))

local notation "v₀" => frontLabel b F x

omit [Fintype κ] in
theorem front_pin (i : Chain s) (n : ℕ) (w : Eliminate.Label b.lo b.hi) (u : Fin w.val.length) :
    ((((Pattern.direct w).at b.unit (Book.sphere F.ratio (x.2 i) n)).2 u).pin) =
      (v₀) i n w u := by
  refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
  change b.unit.val * ((x.2 i).2.val * F.ratio.val ^ n) =
    ((x.2 i).2.val * F.ratio.val ^ n) * b.unit.val
  exact mul_comm _ _

theorem front_separated (i : Chain s) (n : ℕ) (j : κ) (w : (b.inner j).support) :
    disjoint (a₀) ((v₀) i n w.val) := by
  intro u v huv
  exact label_away b (Geometry.apart_points F.ratio.property x i n
    ((clearance_spec b).inner j w u v huv) _ _)

theorem front_inside (i : Chain s) (n : ℕ) (w : Eliminate.Label b.lo b.hi) (u : Fin w.val.length) :
    radius (((v₀) i n w u).1 - (x.2 i).1) + 16 * width (a₀) ((v₀) i n w u) ≤
      Geometry.scale F.ratio.val x i n / 2 := by
  let y : Cut.Atom s := .inr (i,n,w.val.point u,w.val.label u)
  have hy : y ∈ Cut.points i n w.val w.val.point := Multiset.mem_map.mpr ⟨u,Finset.mem_val.mpr (mem_univ _),rfl⟩
  have ht := Geometry.left F.ratio.property (clearance_spec b).small b.small x i n w hy
  unfold frontLabel
  rw [Book.labels,Cut.label_loc]
  exact (add_le_add le_rfl (label_bound b F.ratio x y)).trans ht

theorem front_reach (i : Chain s) (n : ℕ) (w : Eliminate.Label b.lo b.hi) (u : Fin w.val.length) :
    Geometry.scale F.ratio.val x i n ≤ probeSize b * width (a₀) ((v₀) i n w u) := by
  let q := Geometry.scale F.ratio.val x i n
  have hq : 0 < q := Geometry.scale_pos F.ratio.property x i n
  change q ≤ probeSize b * (aperture b * (q * b.unit.val))
  have h : 1 ≤ probeSize b * (aperture b*b.unit.val) :=
    le_trans (by norm_num) (Product.probeSize_template b)
  exact (le_mul_of_one_le_left hq.le h).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
