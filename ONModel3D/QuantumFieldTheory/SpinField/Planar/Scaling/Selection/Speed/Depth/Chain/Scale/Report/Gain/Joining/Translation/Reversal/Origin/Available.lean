module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Read

/-! At the initial board the available packets are exactly the decompositions of all visited subsets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow Acceleration Calibration
open scoped Classical
variable {X Y Z : Finset Site}

open Precision.Circuit
open Translation.Packet (packets mem_packets)
open Translation.Vacuum (pieces)
open Register (lattice)
variable {H : ℝ} {D : Finset (Finset Site)}

theorem available_empty (hH : 0 ≤ H) (X : Finset Site) :
    Board.available H X ∅ = pieces (lattice H) X := by
  ext Y
  rw [Board.available,Vacuum.distant,mem_filter,mem_labels]
  constructor
  · rintro ⟨⟨hy,hc⟩,_⟩
    exact mem_filter.mpr ⟨mem_powerset.mpr hy,Register.connected hc⟩
  intro hy
  refine ⟨⟨mem_powerset.mp (mem_filter.mp hy).1,Packet.piece_connected hH hy⟩,?_⟩
  exact fun _ _ j hj => (notMem_empty j hj).elim

theorem packet_sum {E : Type} [AddCommMonoid E] (hH : 0 ≤ H) (X : Finset Site)
    (f : Finset Site → E) (g : ↥(packets H (Board.available H X ∅)) → E)
    (hg : ∀ D, f (Register.support D.val) = g D) :
    ∑ Y ∈ X.powerset, f Y = ∑ D, g D := by
  rw [← Packet.opening hH X f,← available_empty hH X,← sum_attach,attach_eq_univ]
  exact sum_congr rfl fun D _ => hg D

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
