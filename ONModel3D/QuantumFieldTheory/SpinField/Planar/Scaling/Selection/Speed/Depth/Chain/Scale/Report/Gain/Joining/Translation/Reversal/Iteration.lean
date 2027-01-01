module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Short

/-! Analyticity is checked only where the old and new readings occupy actual cells. No analytic behavior is required outside the trial. -/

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

variable {a f : ℂ → Finset Site → ℂ}

theorem subset_sites (hd : D ⊆ labels H U j) : support D ⊆ U j := by
  intro x hx
  obtain ⟨Y,hY,hy⟩ := mem_support.mp hx
  exact mem_powerset.mp (mem_filter.mp (hd hY)).1 hy

theorem Smooth.collapse (h : Smooth t (U j) q) :
    Smooth t X (fun z => Packet.collapse m H (labels H U j) z (q z)) := by
  intro T _
  unfold Packet.collapse
  refine analyticAt_fun_sum _ fun c _ => (analyticAt_id.pow _).mul ?_
  exact h _ (subset_sites (Packet.within c))

theorem Smooth.pass (h : Smooth t (U j) q) (hv : V ⊆ labels H U j) :
    Smooth t X (fun z => Packet.pass m H (labels H U j) q V z) := by
  intro T _
  unfold Packet.pass
  refine analyticAt_fun_sum _ fun c _ => (analyticAt_id.pow _).mul ?_
  exact h _ (subset_sites (union_subset hv (Packet.within c)))

theorem Smooth.rise (h : Smooth t (U 1) q) (hr : Legal m H U N (q t) t)
    (hj : j ≤ N) :
    Smooth t (U (j+1)) (fun z => Reversal.rise m H U (q z) z j) := by
  induction j with
  | zero => exact h
  | succ i ih =>
    have hh := ih (by omega)
    simp only [Reversal.rise]
    exact (hh.residual hh (hr i hj)).collapse

theorem Smooth.descend (h : Smooth t (U 1) q) (hr : Legal m H U N (q t) t)
    (hj : j < N) (hf : Smooth t (U (j+1)) q') (hv : V ⊆ labels H U (j+1)) :
    Smooth t (U (j+2)) (fun z => Reversal.descend m H U z (q z) j D (q' z) V) := by
  have hh := h.rise hr hj.le
  exact (hh.marked hf (hr j hj) D).pass hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
