module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Child

/-! Evaluate the short marked history. The available region only restricts the magnetic input, never the residual scalars. -/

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

open Translation.Packet (scale weight branches remainder nextMark capacity advance)
variable {α : ℂ}

def descend (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (t : ℂ) (z : Reading)
    (j : ℕ) (D : Finset (Finset Site)) (b : Reading) (V : Finset (Finset Site)) :=
  child m H (labels H U (j+1)) D t (rise m H U z t j) b V

def short (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (t : ℂ) (z : Reading)
    (j : ℕ) (M : Finset Site) (D : Finset (Finset Site)) (b : Reading) : ℕ → ℂ
  | 0 => b ∅
  | n+1 => ∑ V ∈ branches m H (labels H U (j+1)) (labels H U (j+1)) M,
      t^size V * short m H U t z (j+1) (nextMark m M V) (remainder m H U (j+1) M V)
        (descend m H U t z j D b V) n

def tail (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (t : ℂ) (z : Reading)
    (ℓ j : ℕ) (M : Finset Site) (D : Finset (Finset Site)) (b : Reading)
    (ω : Finset Site → ℂ) (α : ℂ) (V : Finset (Finset Site)) :=
  α*(Packet.scale ω V)⁻¹ * short m H U t z (j+1) (nextMark m M V) (remainder m H U (j+1) M V)
    (descend m H U t z j D b V) (ℓ/4-(j+1))

theorem retained (hH : 0 ≤ H) {ω : Finset Site → ℂ} (hw : ∀ X, ω X ≠ 0) :
    Packet.retainedValue m hH (labels H U (j+1)) (labels H U (j+1)) M
      (Packet.weight ω t) (tail m H U t z ℓ j M D b ω α) ℓ (j+1) =
      α * short m H U t z j M D b (ℓ/4-j) := by
  by_cases hj : j+1 ≤ ℓ/4
  · rw [Packet.kept hH hj,show ℓ/4-j = ℓ/4-(j+1)+1 by omega,short,mul_sum]
    exact sum_congr rfl fun V _ => refund ω hw _ _ _ _
  rw [Packet.frozen hH (lt_of_not_ge hj),tail,
    Nat.sub_eq_zero_of_le (show ℓ/4 ≤ j by omega),
    Nat.sub_eq_zero_of_le (show ℓ/4 ≤ j+1 by omega),short,short,descend,
    child_empty (S := labels H U (j+1)) hH (fun _ => Packet.piece_connected hH),Packet.scale,prod_empty,inv_one,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
