module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Snapshot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Read
import Mathlib.Tactic.Positivity

/-! The complexified coordinate view incurs the same support factor as its real counterpart. -/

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

def slot (Φ : Frame ι) (u r A : ℝ) (X : Finset Site) :=
  Acceleration.Scalar.extend (view Φ u r A X)

theorem slot_bound (hA : 0 < A) (X : Finset Site) :
    ‖slot Φ u r A X y‖ ≤ A⁻¹^(X.card-1)*‖y‖ := by
  rw [inv_pow]
  exact (slot Φ u r A X).le_of_opNorm_le
    ((Acceleration.Scalar.extend_norm _).trans (Acceleration.Bundle.view_norm hA X)) y

theorem slot_real (x : Activity Φ u r) (X : Finset Site) :
    slot Φ u r A X (Acceleration.Scalar.embed _ x) =
      Acceleration.Scalar.embed _ (view Φ u r A X x) :=
  Acceleration.Scalar.extend_embed _ _

theorem slot_regular {p : ℂ → Hull (Activity Φ u r)} (hp : AnalyticAt ℂ p t) :
    AnalyticAt ℂ (fun z => slot Φ u r A X (p z)) t :=
  ((slot Φ u r A X).analyticAt _).comp hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
