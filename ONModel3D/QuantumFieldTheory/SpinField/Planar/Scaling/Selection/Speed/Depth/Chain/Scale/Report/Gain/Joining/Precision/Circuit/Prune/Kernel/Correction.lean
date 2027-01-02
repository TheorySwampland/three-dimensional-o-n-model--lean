module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Kernel.Prediction

/-! Use the exact rear coefficient at the preceding stage. The absolute front expansion gives a positive majorant without changing the rear word. -/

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

def coefficient (i : Chain s) (n : ℕ) (j : κ) :=
  ∑ u, Book.entry D j u * L (b.rear ℝ (Book.sphere F.ratio (x.2 i) n) u * (P₀) i n)

def correction (i : Chain s) (n : ℕ) : Mark.Space ℝ :=
  ∑ j, coefficient b F L D x i n j • b.front ℝ (Book.sphere F.ratio (x.2 i) n) j

theorem stage_succ (i : Chain s) (n : ℕ) :
    (P₀) i (n+1) = (P₀) i n - correction b F L D x i n := rfl

def absoluteWord (w : Family) : Field 2 → ℝ :=
  fun ω => |(E₀) (Mark.word ℝ w) ω|

def absoluteFront (q : Sphere) (j : κ) : Field 2 → ℝ :=
  ∑ w : (b.inner j).support, |b.inner j w.val| •
    absoluteWord b μ V δ ℓ k ((Pattern.direct w.val).at b.unit q)

def absoluteCorrection (i : Chain s) (n : ℕ) : Field 2 → ℝ :=
  ∑ j, |coefficient b F L D x i n j| •
    absoluteFront b μ V δ ℓ k (Book.sphere F.ratio (x.2 i) n) j

theorem front_le (q : Sphere) (j : κ) (ω : Field 2) :
    |(E₀) (b.front ℝ q j) ω| ≤ absoluteFront b μ V δ ℓ k q j ω := by
  simp only [Book.front,map_sum,map_smul,absoluteFront,Finset.sum_apply]
  refine (abs_sum_le_sum_abs ..).trans ?_
  apply le_of_eq
  refine sum_congr rfl fun _ _ => ?_
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  rfl

theorem correction_le (i : Chain s) (n : ℕ) (ω : Field 2) :
    |(E₀) (correction b F L D x i n) ω| ≤ absoluteCorrection b F L D x μ V δ ℓ k i n ω := by
  simp only [correction,map_sum,map_smul,absoluteCorrection,Finset.sum_apply]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (front_le b μ V δ ℓ k _ j ω) (abs_nonneg _)

local notation "Z₀" => predict b F L D x μ V δ ℓ k L₀
local notation "cut₀" => absoluteCorrection b F L D x μ V δ ℓ k
variable {F x μ}

theorem predict_step (ha : Fit F) (hx : Diagram.Valid F.protect F.ratio.val x)
    (hm : Markov μ) (hc : Precision.Forest.Control F.protect F.ratio.val L₀ C K ρ γ)
    (i : Chain s) {n : ℕ} (hn : n ≤ s.2.2 i) (hb : Capped μ₀ ((cut₀) i n)) :
    (fun ω => |(Z₀) i (n+1) ω|) ≤ᵐ[μ₀]
      shadow μ ((cut₀) i n) (x.2 i).1 ((q₀) i n) +
      shadow μ (fun ω => |(Z₀) i n ω|) (x.2 i).1 ((q₀) i n) := by
  have he : (Z₀) i (n+1) = shadow μ ((E₀) ((P₀) i (n+1))) (x.2 i).1 ((q₀) i n) := rfl
  rw [he,stage_succ,map_sub]
  refine (predict_previous b L D V δ ℓ k ha hx hm hc i hn).step ?_
    (eval_capped ..) hb (.of_forall (correction_le b F L D x μ V δ ℓ k i n))
  intro z hz
  rw [Metric.mem_ball,Volume.dist_center,not_lt]
  exact hz.1.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
