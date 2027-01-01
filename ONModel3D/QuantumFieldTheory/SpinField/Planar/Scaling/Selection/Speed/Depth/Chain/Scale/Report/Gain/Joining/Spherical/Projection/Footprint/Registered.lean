module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Mount

/-! The actual spherical image is unchanged by restriction to
the singleton support. Prove this on arbitrary bounded tests via
the paired input, without any additional support assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open QFTInfra.Foundation (Point radius)
open Atlas (Space)
open MeasureTheory Set Metric
open scoped ENNReal

namespace Footprint

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open Registration
open Registration.Arm (Anchor)
open Mixed (Graph)

variable {κ : Type} {F F' : Frame κ} {u s K C ε : ℝ}
    {v : Space} {ρ a : Spacing} {M : Model F}

variable {I : Type} {p : I → Space} {i : I} {l δ : ℝ} {η : Wide}

theorem reduce_test (M : Model F) (p : I → Space) (l : ℝ) (i : I) (T : Table.Map Graph) :
    ∃ R : Table.Map Graph, ∀ z : N Graph, N.eval _
        (M.forget p l {i} (M.restrict p l {i} z)) T = N.eval _ z R := by
  unfold Model.forget Model.restrict
  exact ⟨_,fun z => (N.eval_reindex ..).trans (N.eval_push ..)⟩

namespace Mount

variable (e : Mount M F' u s a C ε l ρ) {x y : Slot.Mass F' u}
    {hp : 0 ≤ F'.protect} {hs : s ≤ 1} {ha : a.val ≤ s} {ht : ∃ j : ℤ, a.val = F'.period^j}
    (hy : Micro.Paired η hp hs a ha ht C ε δ x y)

include hy in
theorem supported (z : Anchor (p i)) :
    M.forget p l {i} (M.restrict p l {i} (e.offer z y)) = e.offer z y := by
  apply N.ext
  intro T
  obtain ⟨R,hR⟩ := reduce_test M p l i T
  rw [hR,← sub_eq_zero,← map_sub]
  obtain ⟨L,hL⟩ := send_test (u := u) (s := l) (ρ := ρ) z e.price (R-T)
  change N.eval _ (send z u l ρ e.price y) (R-T) = 0
  rw [hL]
  symm
  refine (map_zero (N.eval _ x)).symm.trans ?_
  refine hy 0 L fun w hw => ?_
  have hv := e.narrow.valid w z e.cube e.chart e.lattice e.room hw
  let g : M.Label p l {i} := ⟨_,hv⟩
  have he : N.eval _ (M.raw l g.val) (R-T) = 0 := by
    rw [map_sub,← hR,M.restrict_raw p l {i} g,M.forget_atom,sub_self]
  rw [map_zero,← hL,map_smul,map_smul,_root_.smul_apply]
  change 0 = _ • N.eval _ (e.offer z _) (R-T)
  rw [e.copy z hp hs ha ht w hw]
  exact (congrArg (fun j : ℝ => ((s/a.val)^δ)^w.val.1 • j) he).trans (smul_zero _)
    |>.symm

end Mount

end Footprint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
