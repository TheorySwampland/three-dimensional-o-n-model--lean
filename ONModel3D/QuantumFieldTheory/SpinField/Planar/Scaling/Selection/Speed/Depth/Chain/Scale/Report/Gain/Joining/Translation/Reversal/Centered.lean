module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Mobius
import Mathlib.Tactic.Ring

/-! The empty column gains the same layer decay as an occupied column after subtracting its constant reading. -/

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

open Reference.Gas (difference)
variable {X₀ : Finset Site}

def centeredColumn (a₀ : Finset Site → ℂ) (Y Z : Finset Site) :=
  basis Y Z - a₀ Z * basis Y ∅

theorem centered_eq (h : Regular t a₀ X) (hx : X.Nonempty) :
    t^X.card * column t a₀ X Y =
      difference (fun W => (pressure t a₀ W)⁻¹ * evaluate t (centeredColumn a₀ Y) W) X := by
  have hh (W) (hw : W ∈ X.powerset) :
      (pressure t a₀ W)⁻¹ * evaluate t (centeredColumn a₀ Y) W =
        (pressure t a₀ W)⁻¹ * evaluate t (basis Y) W - basis Y ∅ := by
    have hp : evaluate t (centeredColumn a₀ Y) W =
        evaluate t (basis Y) W - pressure t a₀ W * basis Y ∅ := by
      simp only [evaluate,centeredColumn,pressure,smul_eq_mul,mul_sub,sum_sub_distrib,sum_mul,mul_assoc]
    rw [hp,mul_sub,inv_mul_cancel_left₀ (h _ (mem_powerset.mp hw))]
  obtain ⟨i,hi⟩ := hx
  have hz : difference (fun _ => basis Y ∅) X = 0 :=
    Reference.Gas.difference.irrelevant _ hi (fun _ _ => rfl)
  rw [extract h,← sub_zero (difference _ X),← hz]
  unfold difference
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun W hw => by dsimp only; rw [hh W hw,mul_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
