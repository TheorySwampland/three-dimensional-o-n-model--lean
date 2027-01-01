module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Iteration

/-! Use the price of the unmarked singletons on the actual lattice for each frozen row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair

open Finset
open scoped Classical

open Translation.Reversal (divide recover recurrence Regular marginal convolution pressure diagonal)

variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G]
    {t : ℂ} {a : Finset Site → ℂ}
    {X Y A B : Finset Site}

open Acceleration.Register (support lattice size mem_support apart_iff)
open Translation.Reversal (gas split_packet split_support support_split table normalizedPacket)
open Translation.Packet (Reading)

variable {D V P : Finset (Finset Site)} {H : ℝ}

open Acceleration.Register (Geometry)
open Turn.Draw (Marked output)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (packets mem_packets labels remaining seedRegister outside)
open Translation.Vacuum (pieces distant)

variable {m : ℕ} {r u δ : ℝ} {Z M W : Finset Site} {T S : Finset (Finset Site)}

open Translation.Reversal.Average (child)
open Translation.Packet (Choice assemble within assembled assemble_output disjoint_choice)


open Translation.Reversal.Average (rise descend Legal)
open Translation.Reversal.Average (branches remainder nextMark)
open Translation.Packet (scale)
variable {U : ℕ → Finset Site} {j N : ℕ} {z b : Reading}
    {w : ℕ → Finset Site → ℂ} {α : ℂ}

open Translation.Reversal (raw raw_nonneg row column feeAt lastCost)
open Translation.Packet (weight)

variable {C K L D₀ B y : ℝ} {M₀ : Finset Site} {b₀ : Reading} {y₀ : ℝ}

open Translation.Reversal (Singles Cheap packetFee read subset_sites)

theorem priced {g : Finset Site → ℂ} {a s : ℝ}
    (h : ∀ j < N, Translation.Reversal.Average.Unpriced m H U g t C K j)
    (hc : Cheap H C K a s) (hH : 0 ≤ H) (hs : 0 < s) (hs' : s ≤ 1)
    (ht : ‖t‖ ≤ s) (hL : packetFee C K s ≤ L) (hK : packetFee C K s ≤ D₀) :
    Priced m H U N t (read g) C K L D₀ := by
  intro j hj V hV
  have hp := mem_packets.mp hV
  have hsing : Singles H C K (j+1) (U (j+1)) (rise m H U (read g) t j) := by
    intro Y hy
    have hy' : Acceleration.Register.Packet H {Y} := by
      refine ⟨?_,?_⟩
      · simpa using Translation.Packet.piece_connected hH hy
      intro X hx Z hz he
      exact (he ((mem_singleton.mp hx).trans (mem_singleton.mp hz).symm)).elim
    have hm := mem_packets.mpr ⟨singleton_subset_iff.mpr hy,hy'⟩
    simpa only [prod_singleton] using h j hj {Y} hm (singleton_nonempty _).ne_empty
  exact (hsing.mono (subset_sites hp.1)).row_le hc hH hs hs' ht hp.2 hL hK

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair
end
