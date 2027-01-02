module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Kernel.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Screen.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Entry
import Mathlib.Tactic.Linarith

/-! Keep the signed conditional predictions through every branch. They have the same exterior pairings as the corresponding polynomials. -/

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

open Letter.Packet.Field.Annulus (band within)
open Recovery.Letter
open Recovery.Strong.Magnetic (info info_le info_mono)
open Product (Situated Screened Markov GuardTest Capped guardRadius)
open Precision.Forest (cap reading room region Control absolute)

variable (μ : FieldLaw 2) {A : Type} [Fintype A]
    (V : Reader (A × Tag.Bits)) (δ ℓ : ℝ) (k : ℕ) {L₀ C K ρ γ : ℝ}
local notation "E₀" => eval μ V δ ℓ (a₀) k
local notation "Y₀" => branch b F L D x
local notation "P₀" => stage b F L D x
local notation "q₀" => guardRadius F.ratio.val L₀ x
local notation "μ₀" => μ.toMeasure

def signed (L₀ : ℝ) : Branch s → Field 2 → ℝ
  | .inl i => (E₀) ((Y₀) (.inl i))
  | .inr i => shadow μ ((E₀) ((Y₀) (.inr i))) (x.2 i).1 (guardRadius F.ratio.val L₀ x i (s.2.2 i))

local notation "X₀" => signed b F L D x μ V δ ℓ k L₀

theorem eval_inside {c r : ℝ} {z : Point 2} {Y : Mark.Space ℝ}
    (h : Y ∈ pieces c (contained c z r)) {R : ℝ} (hr : r ≤ R/2) :
    Measurable[info (within z R)] (eval μ V δ ℓ c k Y) := by
  refine eval_local μ V δ ℓ k h ?_
  intro v hv u hu
  refine (Diagram.radius_triangle u v.1 z).trans ?_
  rw [add_comm]
  exact (add_le_add le_rfl hu.2.le).trans (hv.trans hr)

theorem eval_ball {c r : ℝ} {z : Point 2} {Y : Mark.Space ℝ}
    (h : Y ∈ pieces c (contained c z r)) {R : ℝ} (hr : r ≤ R) :
    Situated μ (Metric.ball (Volume.center z) R) (eval μ V δ ℓ c k Y) := by
  refine ⟨eval_capped .., eval_local μ V δ ℓ k h ?_⟩
  intro v hv u hu
  change Volume.center u ∈ Metric.ball (Volume.center z) R
  rw [Metric.mem_ball,Volume.dist_center]
  refine (Diagram.radius_triangle u v.1 z).trans_lt ?_
  rw [add_comm]
  exact (add_lt_add_of_le_of_lt le_rfl hu.2).trans_le (hv.trans hr)

variable {F x μ}

theorem branch_screen (ha : Fit F) (hx : Diagram.Valid F.protect F.ratio.val x)
    (hm : Markov μ) (hL : 1 ≤ L₀) (j : Branch s) :
    Screened μ (room F.ratio.val L₀ x j) ((E₀) ((Y₀) j)) ((X₀) j) := by
  cases j with
  | inl i =>
    refine (eval_ball μ V δ ℓ k (branch_pieces b L D ha hx (.inl i)) ?_).screened
    have hv := Diagram.positive F.ratio.property x (Diagram.last (.inl i))
    exact (le_mul_of_one_le_left hv.le hL).trans
      (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hL) hv.le) one_le_two)
  | inr i =>
    rw [Product.guard_room,signed]
    refine hm.screened (Product.guardRadius_pos F.ratio.property hL x i _) (eval_capped ..) ?_
    rw [branch_chain b L D ha]
    refine eval_inside μ V δ ℓ k (stage_pieces b L D ha hx i le_rfl) ?_
    rw [Product.guardRadius,mul_assoc]
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (Geometry.scale_pos F.ratio.property x i _).le hL) zero_le_two

theorem forest_screen (ha : Fit F) (hx : Diagram.Valid F.protect F.ratio.val x)
    (hm : Markov μ) (hc : Precision.Forest.Control F.protect F.ratio.val L₀ C K ρ γ) (p : Option (Branch s)) :
    Screened μ (Precision.Forest.region F.protect F.ratio.val L₀ x p) ((E₀) (∏ j ∈ (Γ) p, (Y₀) j))
      (Precision.Forest.reading F.protect F.ratio.val x (X₀) p) := by
  rw [map_prod]
  exact Screened.product (fun j _ => branch_screen b L D V δ ℓ k ha hx hm hc.radius j)
    (Precision.Forest.siblings hx hc.outer hc.ratio hc.margin p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
