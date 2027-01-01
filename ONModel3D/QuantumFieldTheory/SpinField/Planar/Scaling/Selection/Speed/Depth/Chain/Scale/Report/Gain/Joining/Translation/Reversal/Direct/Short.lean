module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Retain

/-! Every retained history still averages over all legal markings of each fine packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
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

open Average (lift pass branches nextMark remainder)
open Translation.Packet (capacity allowance)
variable {α : ℂ} {ω : Finset Site → ℂ}

open Average (kept collected)

theorem child_empty : child m H S D t b Draw.empty ∅ = b ∅ := by
  simp [child,Average.pass,Draw.empty,Average.assemble_empty,size,Draw.cost,mask]

def short (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (t : ℂ)
    (j : ℕ) (M : Finset Site) (D : Finset (Finset Site)) (b : Reading) : ℕ → ℂ
  | 0 => b ∅
  | n+1 => ∑ V ∈ branches m H (labels H U (j+1)) M,
      (Draw.price V.1:ℂ) * (t^size V.1 *
        short m H U t (j+1) (nextMark m M V) (remainder m H U (j+1) M V)
          (descend m H U t j D b V) n)

def tail (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (t : ℂ)
    (ℓ j : ℕ) (M : Finset Site) (D : Finset (Finset Site)) (b : Reading)
    (ω : Finset Site → ℂ) (α : ℂ) (V : Marked) :=
  α*(Packet.scale ω V.1)⁻¹ * short m H U t (j+1) (nextMark m M V)
    (remainder m H U (j+1) M V) (descend m H U t j D b V) (ℓ/4-(j+1))

theorem retained (hw : ∀ X, ω X ≠ 0) :
    kept m H (labels H U (j+1)) M (Packet.weight ω t) (tail m H U t ℓ j M D b ω α) ℓ (j+1) =
      α * short m H U t j M D b (ℓ/4-j) := by
  rw [kept]
  split
  · rw [collected,show ℓ/4-j = ℓ/4-(j+1)+1 by omega,short,mul_sum]
    refine sum_congr rfl fun V _ => ?_
    rw [tail,refund _ hw,mul_left_comm]
  rw [tail,Nat.sub_eq_zero_of_le (show ℓ/4 ≤ j by omega),
    Nat.sub_eq_zero_of_le (show ℓ/4 ≤ j+1 by omega),short,short,descend,child_empty]
  simp [Packet.scale,Draw.empty]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
