module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Preserves

/-! Detect a physical vector by testing against any total set of
lattice representatives. One scalar norm equality upgrades weak
readings to strong convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Cone

open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Cross.Plane (State)

variable {ι : Type*} {u : Ultrafilter ι} {P : Fiber} {F : Frame P (u : Filter ι)}
  {v w : ι → State} {x y z : P.E}

/-- Any total set of lattice probes is allowed. -/
structure Tests (F : Frame P (u : Filter ι)) (R : (ι → State) → P.E → Prop) : Prop where
  realizes : ∀ v x, R v x → Realizes F v x
  dense : Dense {x | ∃ v, R v x}

variable {R : (ι → State) → P.E → Prop}

theorem Tests.ext (ht : Tests F R) (he : ∀ w y, R w y → ⟪x,y⟫_ℝ = ⟪z,y⟫_ℝ) :
    x = z := by
  refine ext_inner_right ℝ fun y => closure_minimal ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) (ht.dense y)
  rintro t ⟨w,hw⟩
  exact he w t hw

def Reads (R : (ι → State) → P.E → Prop) (u : Ultrafilter ι) (v : ι → State) (x : P.E) : Prop :=
  ∀ w y, R w y → Tendsto (fun i => ⟪v i,w i⟫_ℝ) (u : Filter ι) (𝓝 ⟪x,y⟫_ℝ)

theorem Tests.identify (ht : Tests F R) (hv : Member F v) (hr : Reads R u v x) :
    Realizes F v x := by
  obtain ⟨z,hz⟩ := hv
  have he : z = x := ht.ext fun w y hw =>
    tendsto_nhds_unique (hz.pair (ht.realizes w y hw)) (hr w y hw)
  exact he ▸ hz

theorem Tests.saturate [CompleteSpace P.E] (ht : Tests F R) (hr : Reads R u v x)
    (hn : Tendsto (fun i => ‖v i‖) (u : Filter ι) (𝓝 ‖x‖)) :
    Realizes F v x := by
  have hf : Tendsto (fun i => ‖Cross.Plane.embed (v i)‖) (u : Filter ι) (𝓝 ‖x‖) :=
    hn.congr fun _ => (Cross.Plane.embed.norm_map _).symm
  obtain ⟨z,_,hz⟩ := Mixing.project F (by positivity)
    (hf.eventually_le_const (lt_add_one _))
  have he : z = x := by
    refine ht.ext fun w y hw => ?_
    have h₁ : Tendsto (fun i => ⟪F.lift i y,Cross.Plane.embed (v i)⟫_ℝ)
        (u : Filter ι) (𝓝 ⟪z,y⟫_ℝ) := (hz y).congr fun i => real_inner_comm ..
    have h₂ := Cross.inner_move h₁ (ht.realizes w y hw) hf
    refine tendsto_nhds_unique h₂ ((hr w y hw).congr fun i => ?_)
    rw [Cross.Plane.embed.inner_map_map,real_inner_comm]
  subst z
  refine F.strong x hf ?_
  simpa only [real_inner_self_eq_norm_sq] using hz x

end Cone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
