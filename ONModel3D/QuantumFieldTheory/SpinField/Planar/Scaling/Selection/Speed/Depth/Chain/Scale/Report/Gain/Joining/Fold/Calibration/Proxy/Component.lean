module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Complex.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Exterior

/-! The marked part and the ordinary packet of a support are determined by the support itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy.Seed

open Reference Finset Filter Metric
open Acceleration.Register
open Translation.Packet (packets mem_packets grid seedRegister remaining outside)
open Translation.Attach (starts)
open Shield.Final.Fair (SlotIndex degree append payment)
open Shield.Final.Direct (Prefix Route)
open scoped Classical Topology

variable {A : Type} [MeasurableSpace A] {Z : Tilt A}
    {m N : ℕ} {H s : ℝ} {hH : 0 ≤ H}
    {U : ℕ → Finset Site} {X M W : Finset Site} {T : Finset (Finset Site)}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Joining.Precision.Partition (free_disjoint)

def cluster (m : ℕ) (Z : Tilt A) (hH : 0 ≤ H) (M X : Finset Site) :=
  X.filter fun i => ∃ W ∈ starts (grid Z.zone hH) (seedRegister m M) Z.zone, W ⊆ X ∧ i ∈ W

def residual (m : ℕ) (Z : Tilt A) (hH : 0 ≤ H) (M X : Finset Site) :=
  split H (X \ cluster m Z hH M X)

theorem identify (hw : W ∈ starts (grid Z.zone hH) (seedRegister m M) Z.zone)
    (hx : W ⊆ X) (hf : X \ W ⊆ Attach.remote Z (grid Z.zone hH)
      ((seedRegister m M).current 0) W) : cluster m Z hH M X = W := by
  refine Subset.antisymm ?_ (fun i hi => mem_filter.mpr ⟨hx hi,W,hw,hx,hi⟩)
  intro i hi
  obtain ⟨_,V,hv,hx',hi⟩ := mem_filter.mp hi
  have hd : (inferInstance : DecidableEq Site) = (fun a b => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  refine Joining.Precision.Partition.contains (S := Z.zone) (mem_filter.mp hv).2 hx' ?_ hi
  rw [← hd]
  exact hf

theorem recover (hw : W ∈ starts (grid Z.zone hH) (seedRegister m M) Z.zone)
    (ht : T ∈ packets H (outside H Z.zone (M ∪ W))) :
    cluster m Z hH M (W ∪ support T) = W ∧ residual m Z hH M (W ∪ support T) = T := by
  rw [← Shield.Final.first (m := m) Z hH M W] at ht
  have hf : support T ⊆ Attach.remote Z (grid Z.zone hH) ((seedRegister m M).current 0) W := by
    intro i hi
    obtain ⟨Y,hy,hi⟩ := mem_support.mp hi
    exact mem_powerset.mp (mem_filter.mp ((mem_packets.mp ht).1 hy)).1 hi
  have he := union_sdiff_cancel_left (free_disjoint hf)
  have hc := identify hw (X := W ∪ support T) subset_union_left (by rw [he]; exact hf)
  exact ⟨hc,by rw [residual,hc,he,split_support (mem_packets.mp ht).2]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy.Seed
end
