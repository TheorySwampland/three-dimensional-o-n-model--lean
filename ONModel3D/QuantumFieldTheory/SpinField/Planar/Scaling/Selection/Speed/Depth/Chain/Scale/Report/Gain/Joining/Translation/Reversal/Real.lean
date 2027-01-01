module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition.Real

/-! A real observation can be handed directly to the registered layer after charging its denominator exactly once. -/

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

theorem real_value {τ : ℝ} {v : Finset (Finset Site) → ℝ}
    (hH : 0 ≤ H) (h : Regular τ (scalars H v) U)
    (hd : D ⊆ pieces (lattice H) U) (z : ℝ) (b : Finset (Finset Site) → ℝ) :
    Joining.Precision.Partition.value H D z (restore τ b) =
      Joining.Precision.Partition.value H (pieces (lattice H) U)
        (z / pressure τ (scalars H v) U)
        (restore τ (normalizedPacket τ H (scalars H v) (mask D b))) := by
  rw [Joining.Precision.Partition.value,Joining.Precision.Partition.value,
    masked τ H hd b,div_eq_inv_mul,div_eq_inv_mul]
  exact update hH h (mask D b) z

theorem real_regular {τ : ℝ} {v : Finset (Finset Site) → ℝ} {w : Finset Site → ℝ}
    (hH : 0 ≤ H)
    (hs : (blocks (lattice H)).Small (charge τ v) w (pieces (lattice H) U)) :
    Regular τ (scalars H v) U := by
  intro X hx
  rw [scalar_partition hH]
  refine (hs.restrict ?_).nonzero
  intro Y hy
  obtain ⟨hY,hc⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hY).trans hx),hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
