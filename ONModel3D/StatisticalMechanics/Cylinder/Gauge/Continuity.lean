module

public import ONModel3D.StatisticalMechanics.Cylinder.Gauge.Definition

/-! The reflected frame is continuous at the selected axis, including in two spin dimensions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Gauge

open Filter MeasureTheory Direction
open Cylinder.Frame
open Vacuum (turn orthogonal)
open Restriction (H)
open Character (haar)
open scoped InnerProductSpace Topology

variable {N L : ℕ+}

theorem opposite_ne (x : Spin N) : opposite x ≠ x := by
  intro he
  have h : -x.val = x.val := congrArg Subtype.val he
  have hz : x.val = 0 := by
    have hh : (2 : ℝ) • x.val = 0 := by
      rw [two_smul]
      exact (congrArg (· + x.val) h.symm).trans (neg_add_cancel _)
    exact (smul_eq_zero.mp hh).resolve_left two_ne_zero
  have hx := norm_eq_of_mem_sphere x
  rw [hz, norm_zero] at hx
  exact zero_ne_one hx

theorem pick_continuous_apply (v : SpinSpace N) {x : Spin N} (hx : x ≠ north N) :
    ContinuousAt (fun p => orthogonal (pick p) v) x := by
  simp only [pick, asMatrix_apply, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply]
  have hc : Continuous fun y : Spin N => (north N).val - y.val :=
    continuous_const.sub continuous_subtypeVal
  have hd : (north N).val - x.val ≠ 0 := sub_ne_zero.mpr (fun h => hx (Subtype.ext h.symm))
  have hq : ContinuousAt (fun y : Spin N =>
      ⟪(north N).val - y.val, v⟫_ℝ / (‖(north N).val - y.val‖ ^ 2)) x :=
    (hc.inner continuous_const).continuousAt.div ((hc.norm.pow 2).continuousAt)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hd))
  exact (((hq.smul hc.continuousAt).const_smul (2 : ℕ)).sub continuousAt_const).neg

theorem pick_continuous {x : Spin N} (hx : x ≠ north N) : ContinuousAt pick x := by
  rw [ContinuousAt, tendsto_subtype_rng]
  change Tendsto (fun p : Spin N => fun i j => (pick p).val i j) (𝓝 x)
    (𝓝 (fun i j => (pick x).val i j))
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simp only [entry]
  exact ((PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i).continuousAt.comp
    (pick_continuous_apply _ hx)).tendsto

theorem continuous_adjust (N : ℕ+) : ContinuousAt adjust (north N) := by
  have hp := (pick_continuous (opposite_ne (north N))).comp
    (continuous_opposite N).continuousAt
  exact continuousAt_const.mul hp.inv

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Gauge
end
