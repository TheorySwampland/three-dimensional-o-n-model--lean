module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Column

/-! Inclusion and exclusion on the support recover an exact coefficient without recursively pricing the diagonal. -/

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

theorem zeta_unique {g h : Finset Site → ℂ}
    (he : ∀ Y ⊆ X, ∑ Z ∈ Y.powerset, g Z = ∑ Z ∈ Y.powerset, h Z) : g X = h X := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    have hz := he X Subset.rfl
    have hx : X ∈ X.powerset := mem_powerset.mpr Subset.rfl
    rw [← add_sum_erase _ _ hx,← add_sum_erase _ h hx] at hz
    suffices g X + (∑ Y ∈ X.powerset.erase X, h Y) = h X + ∑ Y ∈ X.powerset.erase X, h Y from add_right_cancel this
    refine Eq.trans ?_ hz
    congr 1
    refine sum_congr rfl fun Y hy => Eq.symm (ih Y (mem_ssubsets.mp hy) ?_)
    exact fun Z hZ => he Z (hZ.trans (mem_ssubsets.mp hy).1)

theorem extract (h : Regular t a₀ X) :
    t^X.card * column t a₀ X Y =
      difference (fun W => (pressure t a₀ W)⁻¹ * evaluate t (basis Y) W) X := by
  refine zeta_unique (g := fun W => t^W.card * column t a₀ W Y)
    (h := difference (fun W => (pressure t a₀ W)⁻¹ * evaluate t (basis Y) W)) ?_
  intro W hw
  rw [Reference.Gas.difference.total,normalized (fun A ha => h A (ha.trans hw) :
    Regular t a₀ W),smul_eq_mul,inv_mul_cancel_left₀ (h W hw)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
