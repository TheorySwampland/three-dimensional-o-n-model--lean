module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Power

/-! Choose an exact lattice dilation leaving room around the whole observed box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit

open Network Network.Flow Finset
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested)
open Letter.Period.Magnetic.Recovery.Seed (frameAt slot_nodes act_compose)
open Network.Flow.Slot (Mass Local)
open scoped Classical

open Critical Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Match
open Letter.Period.Magnetic.Report (Grading)
open Lookup.Symmetry.Interval.Leg (power_width power_top)
open scoped Topology
variable {κ : Type} {F : Frame κ} {m M N : ℕ} (G : Grading F m) (ℓ : ℕ)

theorem fine_mesh : Tendsto (fun n => (Recovery.Letter.Bump.mesh n).val) atTop (𝓝 0) := by
  have ht : Tendsto width atTop atTop :=
    tendsto_atTop_mono (f := fun L : ℕ => L) (fun L => by unfold width; omega) tendsto_id
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)

include G in
theorem fit (hm : 0 < m) (M : ℕ) :
    ∃ N : ℕ, M < N ∧ (Recovery.Letter.Bump.mesh N).val ≤ (Slot.scale F ℓ).val ∧
      ∃ p : ℤ, (Recovery.Letter.Bump.mesh N).val = F.period^p := by
  have hB : 1 < width m := by unfold width; omega
  obtain ⟨j,hj,hf⟩ := ((power_top hB).eventually
    ((eventually_gt_atTop M).and (fine_mesh.eventually (ge_mem_nhds
      (Slot.scale F ℓ).property)))).exists
  obtain ⟨p,hp⟩ := G.lattice
  refine ⟨_,hj,hf,-(p*(j:ℤ)),?_⟩
  change (width (((width m)^j-1)/2):ℝ)⁻¹ = _
  have ho : _root_.Odd (width m) := ⟨m,rfl⟩
  rw [power_width ho,Nat.cast_pow,hp,zpow_neg,zpow_mul,zpow_natCast]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
