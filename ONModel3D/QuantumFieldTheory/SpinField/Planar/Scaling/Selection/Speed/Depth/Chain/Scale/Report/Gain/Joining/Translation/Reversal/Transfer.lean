module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Decompose

/-! A common scalar factor is removed from each observation before reindexing the next layer. The numerator alone may omit supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

variable {K E : Type} [_root_.Field K] [AddCommGroup E] [Module K E]
    {t : K} {a : Finset Site → K} {f : Finset Site → E} {X Y U : Finset Site}

open Vacuum (pieces available distant)
open Translation.Packet (packets mem_packets)
variable {H : ℝ} {D S P : Finset (Finset Site)} {b : Finset (Finset Site) → E}

def normalizedPacket (t : K) (H : ℝ) (a : Finset Site → K)
    (b : Finset (Finset Site) → E) (D : Finset (Finset Site)) :=
  divide t a (table H b) (support D)

theorem regroup (hH : 0 ≤ H) (h : Regular t a U) (b : Finset (Finset Site) → E) :
    (∑ D ∈ packets H (pieces (lattice H) U), restore t b D) =
      pressure t a U • ∑ D ∈ packets H (pieces (lattice H) U),
        restore t (normalizedPacket t H a b) D := by
  rw [aggregate hH,aggregate hH,normalized h (table H b)]
  have he : table H (normalizedPacket t H a b) = divide t a (table H b) := by
    funext X
    rw [table,normalizedPacket,support_split]
  rw [he]

theorem update (hH : 0 ≤ H) (h : Regular t a U)
    (b : Finset (Finset Site) → E) (z : K) :
    z⁻¹ • (∑ D ∈ packets H (pieces (lattice H) U), restore t b D) =
      (z / pressure t a U)⁻¹ • ∑ D ∈ packets H (pieces (lattice H) U),
        restore t (normalizedPacket t H a b) D := by
  rw [regroup hH h b,smul_smul,inv_div,div_eq_mul_inv,mul_comm z⁻¹]

theorem preserves_empty (hH : 0 ≤ H) (ha : a ∅ = 1) (b : Finset (Finset Site) → E) :
    normalizedPacket t H a b ∅ = b ∅ := by
  rw [normalizedPacket,show support ∅ = ∅ by simp [support],zero_value ha,table,split_empty hH]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
