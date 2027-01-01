module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Rise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.Transfer

/-! Transport the unstripped physical table directly. This identity also holds at zero price. -/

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


open Normalize (Restores)
variable {G : ℂ → Finset Site → ℂ} {g : Finset Site → ℂ}

def relay (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (g : Finset Site → ℂ) : ℕ → Reading
  | 0 => read g
  | j+1 => fun T => ∑ c : Draw.Choice m H (labels H U (j+1)) T,
      Draw.cost c • relay m H U g j (Draw.assemble c)

theorem below (geo : Geometry m H r u δ) (ht : T ∈ packets H P)
    (c : Draw.Choice m H S T) : Draw.assemble c ∈ packets H S :=
  mem_packets.mpr ⟨Draw.within c,Shield.Final.Fair.packet geo (mem_packets.mp ht).2 c⟩

theorem restored (geo : Geometry m H r u δ) (hg : Restores (U 1) t G g)
    (ht : T ∈ packets H (labels H U (j+1))) :
    Packet.restore t (rise m H U (read g) t j) T = relay m H U (G t) j T := by
  induction j generalizing T with
  | zero =>
    rw [relay,rise,Packet.restore,read,read,← (mem_packets.mp ht).2.support_card]
    exact (hg _ (subset_sites (mem_packets.mp ht).1)).symm
  | succ j ih =>
    rw [relay,rise,Average.restore_lift (mem_packets.mp ht).2]
    exact sum_congr rfl fun c _ => congrArg (Draw.cost c • ·) (ih (below geo ht c))

theorem relay_regular (geo : Geometry m H r u δ) (hg : Local t (U 1) G)
    (ht : T ∈ packets H (labels H U (j+1))) :
    AnalyticAt ℂ (fun w => relay m H U (G w) j T) t := by
  induction j generalizing T with
  | zero => exact hg _ (subset_sites (mem_packets.mp ht).1)
  | succ j ih =>
    simp only [relay,Complex.real_smul]
    exact analyticAt_fun_sum _ fun c _ => analyticAt_const.mul (ih (below geo ht c))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
