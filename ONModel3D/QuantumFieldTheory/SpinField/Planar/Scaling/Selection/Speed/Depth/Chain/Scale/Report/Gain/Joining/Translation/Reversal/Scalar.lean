module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Layer

/-! The extracted factor is the original hard-core scalar partition. One smallness condition covers every restriction. -/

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

def scalars (H : ℝ) (u : Finset (Finset Site) → K) (X : Finset Site) :=
  ∏ Y ∈ split H X, u {Y}

def charge (t : K) (u : Finset (Finset Site) → K) (X : Finset Site) :=
  t^X.card * u {X}

theorem scalar_empty (hH : 0 ≤ H) (u : Finset (Finset Site) → K) : scalars H u ∅ = 1 := by
  rw [scalars,split_empty hH,prod_empty]

theorem scalar_partition (hH : 0 ≤ H) (t : K) (u : Finset (Finset Site) → K) (U : Finset Site) :
    pressure t (scalars H u) U = (blocks (lattice H)).partition (charge t u) (pieces (lattice H) U) := by
  have hs : ∀ X ∈ pieces (lattice H) U, Precision.Count.Connected H X :=
    fun _ => Packet.piece_connected hH
  rw [pressure,← Packet.opening hH,Gas.partition,← Packet.packets_eq hs]
  refine sum_congr rfl fun D hD => ?_
  have hp := (mem_packets.mp hD).2
  rw [scalars,hp.support_card,split_support hp]
  simp only [charge,size,prod_mul_distrib,prod_pow_eq_pow_sum]

theorem scalar_regular {t : ℂ} {b : Finset (Finset Site) → ℂ} {w : Finset Site → ℝ}
    (hH : 0 ≤ H) (hs : (blocks (lattice H)).Small (charge t b) w (pieces (lattice H) U)) :
    Regular t (scalars H b) U := by
  intro X hx
  rw [scalar_partition hH]
  refine (hs.restrict ?_).nonzero
  intro Y hy
  obtain ⟨hY,hc⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hY).trans hx),hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
