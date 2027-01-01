module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Transfer

/-! The observation may exclude magnetic supports. Pure scalar overlaps are still normalized using the full layer. -/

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

variable {u : Finset (Finset Site) → K}

def mask (D : Finset (Finset Site)) (b : Finset (Finset Site) → E)
    (T : Finset (Finset Site)) := if T ⊆ D then b T else 0

theorem masked (t : K) (H : ℝ) (hd : D ⊆ S) (b : Finset (Finset Site) → E) :
    (∑ T ∈ packets H D, restore t b T) =
      (∑ T ∈ packets H S, restore t (mask D b) T) := by
  have he : packets H D = (packets H S).filter (· ⊆ D) := by
    ext T
    rw [mem_filter,mem_packets,mem_packets]
    exact ⟨fun h => ⟨⟨h.1.trans hd,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  rw [he,sum_filter]
  refine sum_congr rfl fun T _ => ?_
  rw [restore,restore,mask]
  split <;> simp

theorem marked (hH : 0 ≤ H) (h : Regular t a U)
    (hd : D ⊆ pieces (lattice H) U) (b : Finset (Finset Site) → E) :
    (∑ T ∈ packets H D, restore t b T) =
      pressure t a U • ∑ T ∈ packets H (pieces (lattice H) U),
        restore t (normalizedPacket t H a (mask D b)) T := by
  rw [masked t H hd,regroup hH h]

theorem marked_ratio (hH : 0 ≤ H) (h : Regular t a U)
    (hd : D ⊆ pieces (lattice H) U) (b : Finset (Finset Site) → E) (u : Finset (Finset Site) → K) :
    (∑ T ∈ packets H (pieces (lattice H) U), restore t u T)⁻¹ •
      (∑ T ∈ packets H D, restore t b T) =
    (∑ T ∈ packets H (pieces (lattice H) U), restore t (normalizedPacket t H a u) T)⁻¹ •
      (∑ T ∈ packets H (pieces (lattice H) U), restore t (normalizedPacket t H a (mask D b)) T) := by
  rw [marked hH h hd,regroup hH h u,smul_eq_mul,mul_inv_rev,smul_smul,
    mul_assoc,inv_mul_cancel₀ (h _ Subset.rfl),mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
