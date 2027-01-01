module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Column
import Mathlib.Tactic.Positivity

/-! The row sum of absolute scalar responses controls a readout with arbitrary target space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open scoped Classical Topology
open Real (exp)
open Filter Metric

variable {m j n N ℓ k p : ℕ} {H r u δ s B c v : ℝ} {t : ℂ}
    {U U' : ℕ → Finset Site} {M X W : Finset Site}
    {D S P V : Finset (Finset Site)} {z b : Reading}
    {q q' : ℂ → Reading} {w : ℕ → Finset Site → ℂ}
    {R : Register Site}

open Translation.Packet (allowance capacity weight)
open Precision.Count (constant fee fee_pos degree neighbors)
variable {L D₀ a K C κ ρ : ℝ}

variable {g : Finset Site → ℂ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a₀ : Finset Site → ℂ} {f : Finset Site → E} {Y Z : Finset Site}

def row (t : ℂ) (a₀ : Finset Site → ℂ) (p : Finset Site → ℝ) (X : Finset Site) :=
  ∑ Y ∈ X.powerset, ‖column t a₀ X Y‖*p Y

theorem divide_le {p : Finset Site → ℝ} (hf : ∀ Y ⊆ X, ‖f Y‖ ≤ B*p Y) :
    ‖divide t a₀ f X‖ ≤ B*row t a₀ p X := by
  rw [columns t a₀ f (Subset.refl X),row,mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun Y hy => ?_)
  rw [norm_smul,mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (hf _ (mem_powerset.mp hy)) (norm_nonneg _)

theorem row_nonneg {p : Finset Site → ℝ} (h : ∀ X, 0 ≤ p X) :
    0 ≤ row t a₀ p X :=
  sum_nonneg fun Y _ => mul_nonneg (norm_nonneg _) (h Y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
