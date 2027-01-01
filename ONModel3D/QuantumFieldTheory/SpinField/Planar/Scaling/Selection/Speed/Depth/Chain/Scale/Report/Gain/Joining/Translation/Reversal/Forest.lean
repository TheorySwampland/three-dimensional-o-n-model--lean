module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Stipend
import Mathlib.Analysis.Analytic.CPolynomial

/-! Read a finite forest on the actual activity and the prescribed support positions. -/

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



open Network Network.Flow
open Acceleration.Support (Space Fiber)
open Acceleration.Scalar (Hull)
open Precision.Forest (totalPrice operator operator_norm operator_point)

variable {ι : Type} {Φ : Frame ι} {η : Wide} {T : Finset (Finset Site)}
    {ω : Finset Site → ℂ} {v₀ : ℂ}

variable {G : ℂ → Finset Site → ℂ} {F : ℂ → ℂ}

open Acceleration.Bundle (Activity view)
variable {A : ℝ} {y : Hull (Activity Φ u r)}

variable {P₁ : Fin T.card → Finset Site}
    {p₁ : ℂ → Hull (Activity Φ u r)}
    {p₂ : ℝ → Activity Φ u r}

def forest (A : ℝ) (R₀ : Precision.Forest.Read (totalPrice Φ u r P₁ η))
    (y : Hull (Activity Φ u r)) : ℂ :=
  extend (operator R₀) (fun i => slot Φ u r A (P₁ i) y)

theorem forest_regular (R₀ : Precision.Forest.Read (totalPrice Φ u r P₁ η))
    (hp : AnalyticAt ℂ p₁ t) :
    AnalyticAt ℂ (fun z => forest (T := T) A R₀ (p₁ z)) t := by
  have hh i : AnalyticAt ℂ (fun z => slot Φ u r A (P₁ i) (p₁ z)) t :=
    slot_regular hp
  exact (extend (operator R₀)).analyticAt.comp (analyticAt_pi_iff.mpr hh)

theorem forest_real (R₀ : Precision.Forest.Read (totalPrice Φ u r P₁ η))
    (x : Activity Φ u r) :
    forest (T := T) A R₀ (Acceleration.Scalar.embed _ x) =
      ↑(operator R₀ fun i => view Φ u r A (P₁ i) x) := by
  simp only [forest,slot_real]
  exact extend_real _ (fun i => view Φ u r A (P₁ i) x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
