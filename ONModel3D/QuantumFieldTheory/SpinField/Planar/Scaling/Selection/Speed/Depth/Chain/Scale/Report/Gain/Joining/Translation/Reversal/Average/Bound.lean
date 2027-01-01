module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Code

/-! Use the actual placement multiplicity to retain the same budget at each parent site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average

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

open Turn
open Turn.Draw (Marked)
variable {T : Finset (Finset Site)} {v₀ : Marked}

open Translation.Packet (capacity allowance)
variable {α : ℂ} {ω : Finset Site → ℂ}

open Draw (Atom atoms code label visible accepted)
variable {f₀ : Marked → ℂ} {a K : ℝ}

theorem unit_norm (ω : Finset Site → ℂ) (i : Atom) :
    ‖unit ω i‖ = Draw.unit (fun X => ‖ω X‖) i := by
  rw [unit,norm_mul,norm_inv,Complex.norm_natCast]
  rfl

theorem atom_bound (hs : ∀ X ∈ S, Connected H X)
    (hk : 0 ≤ K) (ha : Precision.Count.constant H * exp (2-a) ≤ 1/2)
    (hw : ∀ X ∈ S, ‖ω X‖ * exp (a*(X.card-1:ℕ)) ≤ K) (y : Site) :
    (∑ i ∈ atoms S with y ∈ label m i, ‖unit ω i‖ * exp (2*(i.1.card:ℝ))) ≤
      allowance m H*K := by
  simp only [unit_norm]
  refine (Draw.payment_bound hs m (w := fun X => ‖ω X‖) (fun _ => norm_nonneg _) y).trans ?_
  refine (sum_le_sum fun x _ => Precision.Count.weighted hs hk ha hw x).trans_eq ?_
  have he : (Block.tile 0 m y).card = (box m).card := card_map _
  rw [sum_const,nsmul_eq_mul,he,allowance,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average
end
