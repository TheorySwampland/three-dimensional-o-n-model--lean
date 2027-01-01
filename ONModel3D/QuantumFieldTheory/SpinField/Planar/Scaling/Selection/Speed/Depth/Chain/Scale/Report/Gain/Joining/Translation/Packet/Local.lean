module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.CommonBase
import Mathlib.Tactic.Positivity

/-! Average the normalized coefficient estimates against one local magnetic table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

open Filter Metric
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {T T' : Tilt A} {i k m N : ℕ} {H r u δ η K E R B C : ℝ}
    {M W : Finset Site} {f g f' g' : ℂ → ℂ}

open Reflect.Readout (Reads)
open UniqueCFT.Observation
variable {V L : Finset Site} {F : Test A}

variable {D : Finset (Finset Site)}

theorem CommonBase.raw [MeasurableSingletonClass A] (h : CommonBase T T' R k E)
    (hd : T.Disk δ K) (hd' : T'.Disk δ K) (hz : Smooth T 0) (hz' : Smooth T' 0)
    (hf : Reads M F) (hm : inside M R) (hw : inside W R) (hW : W.card ≤ k)
    (hv : inside (support D) R) (hV : (support D).card ≤ k) (hi : i ≤ k) :
    |jet (fun z => rawMarked T F W z D) i - jet (fun z => rawMarked T' F W z D) i| ≤
      baseCost k (cap k δ K)*E := by
  rw [raw_scan _ (hf.extend (hm.subset h.region)) _ _ (hw.subset h.region) (hv.subset h.region),
    raw_scan _ (hf.extend (hm.subset h.region')) _ _ (hw.subset h.region') (hv.subset h.region')]
  let L := M ∪ W ∪ support D
  have hl : inside L R := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact (mem_union.mp h).elim (hm x) (hw x)
    exact hv x h
  have hm' : M ⊆ L := subset_union_left.trans subset_union_left
  have hw' : W ⊆ L := subset_union_right.trans subset_union_left
  have hv' : support D ⊆ L := subset_union_right
  have hc := h.joint hd hd' hz hz' hw hW hv hV
  refine scan_distance (h.same L hl)
    (local_monomial _ hf hm' hw' hv') (local_monomial _ hf hm' hw' hv')
    (fun x => analyticAt_const.mul (hc x).first)
    (fun x => analyticAt_const.mul (hc x).second) ?_
  intro x
  unfold monomial
  rw [jet_const,jet_const,← mul_sub,abs_mul,abs_of_nonneg (hf.pos x)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf.unit x)).trans ((hc x).dist hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
