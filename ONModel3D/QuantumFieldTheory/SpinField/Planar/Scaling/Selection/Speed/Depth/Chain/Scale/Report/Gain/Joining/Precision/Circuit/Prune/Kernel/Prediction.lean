module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Kernel.Screen
import Mathlib.Tactic.Linarith

/-! The first predicted input is the product of the signed children. Later inputs come from the preceding annulus. -/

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
local notation "X₀" => signed b F L D x μ V δ ℓ k L₀

def predict (L₀ : ℝ) (i : Chain s) : ℕ → Field 2 → ℝ
  | 0 => Precision.Forest.reading F.protect F.ratio.val x (signed b F L D x μ V δ ℓ k L₀) (some (.inr i))
  | n+1 => shadow μ ((E₀) ((P₀) i (n+1))) (x.2 i).1 (guardRadius F.ratio.val L₀ x i n)

local notation "Z₀" => predict b F L D x μ V δ ℓ k L₀

theorem predict_first (L₀ : ℝ) (i : Chain s) :
    (fun ω => |predict b F L D x μ V δ ℓ k L₀ i 0 ω|) =
      Precision.Forest.reading F.protect F.ratio.val x
        (absolute (signed b F L D x μ V δ ℓ k L₀)) (some (.inr i)) := by
  funext ω
  simp only [predict,Precision.Forest.reading,Finset.prod_apply,abs_prod,absolute]

theorem predict_final (L₀ : ℝ) (ha : Fit F) (i : Chain s) :
    predict b F L D x μ V δ ℓ k L₀ i (s.2.2 i + 1) = signed b F L D x μ V δ ℓ k L₀ (.inr i) := by
  rw [predict,signed,branch_chain b L D ha]

variable {F x μ}

theorem predict_next (ha : Fit F) (hx : Diagram.Valid F.protect F.ratio.val x)
    (hm : Markov μ) (hl : 1 ≤ L₀) (i : Chain s) {n : ℕ} (hn : n ≤ s.2.2 i) :
    Screened μ (Metric.ball (Volume.center (x.2 i).1) (2*((q₀) i n)))
      ((E₀) ((P₀) i (n+1))) ((Z₀) i (n+1)) := by
  rw [predict]
  refine hm.screened (Product.guardRadius_pos F.ratio.property hl x i n) (eval_capped ..)
    (eval_inside μ V δ ℓ k (stage_pieces b L D ha hx i hn) ?_)
  rw [guardRadius,mul_assoc]
  exact div_le_div_of_nonneg_right
    (le_mul_of_one_le_left (Geometry.scale_pos F.ratio.property x i n).le hl) zero_le_two

theorem predict_previous (ha : Fit F) (hx : Diagram.Valid F.protect F.ratio.val x)
    (hm : Markov μ) (hc : Precision.Forest.Control F.protect F.ratio.val L₀ C K ρ γ)
    (i : Chain s) {n : ℕ} (hn : n ≤ s.2.2 i) :
    Screened μ (Metric.ball (Volume.center (x.2 i).1) (((q₀) i n)/2))
      ((E₀) ((P₀) i n)) ((Z₀) i n) := by
  cases n with
  | zero =>
    rw [predict,stage_zero]
    exact (forest_screen b L D V δ ℓ k ha hx hm hc _).mono (Product.guard_region hc x i)
  | succ n =>
    refine (predict_next b L D V δ ℓ k ha hx hm hc.radius i (Nat.le_of_succ_le hn)).mono
      (Metric.ball_subset_ball ?_)
    rw [Product.guardRadius_succ,le_div_iff₀ two_pos]
    have hB : 4 ≤ F.ratio.val := by nlinarith only [Book.bound ha,ha.ratio]
    have hv := Product.guardRadius_pos F.ratio.property hc.radius x i n
    linarith only [mul_le_mul_of_nonneg_left hB hv.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
