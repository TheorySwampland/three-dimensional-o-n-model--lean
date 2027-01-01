module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Full

/-! Every finite edge has its full singleton packet. Every fixed larger catalogue is eventually present. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Filter StatisticalMechanics
open Acceleration Turn
open Stress.Fixed.Construction.Mesh.Root
open Precision.Count (Connected)
open Experiment (reach reach_enlarges)
open scoped Classical

variable {m N i k : ℕ} {H : ℝ} {X Y U V : Finset Site}

theorem full_labels (hH : 0 ≤ H) (h : ∀ x, x ∈ U ↔ Block.index 0 m x ∈ V)
    (hY : Y ⊆ V) : Full m Y (U.powerset.filter (Connected H)) := by
  rintro z rfl d
  rw [Cluster.child,singleton_subset_iff,mem_filter,mem_powerset,singleton_subset_iff]
  refine ⟨(h _).mpr ?_,Register.singleton_connected hH _⟩
  have he : Block.index 0 m (Block.width m • z + d.val) = z := (Bundle.lattice m).same d z
  rw [he]
  exact hY (mem_singleton_self _)

variable {ι : Type} {f : Filter ι} {R : ι → Finset Site}

theorem labels_eventually (hR : Tendsto R f atTop) (hY : Connected H Y) :
    ∀ᶠ j in f, Y ∈ (R j).powerset.filter (Connected H) :=
  (hR.eventually (eventually_ge_atTop Y)).mono fun _ hj =>
    mem_filter.mpr ⟨mem_powerset.mpr hj,hY⟩

theorem labels_cover (m : ℕ) (hH : 0 ≤ H) (hR : Tendsto R f atTop) (Y : Finset Site) :
    ∀ᶠ j in f, Draw.Covers m H Y ((R j).powerset.filter (Connected H)) := by
  filter_upwards [hR.eventually (eventually_ge_atTop (region m H Y))] with j hj
  intro e he hy X hX
  obtain ⟨hsub,hc⟩ := mem_filter.mp (covers m hH Y e he hy hX)
  exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hsub).trans hj),hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
