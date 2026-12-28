module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase.Compare

/-! Nested large-distance estimates permit a moving endpoint.
Both distances are compared with a third one, chosen after them,
before either width or lattice limit is taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Topology
open Wall (Observable Pair)
open Wall.Separation.Distance (Uniform)
open Mixing (averaged)
open Delete.Exterior (Motion PointField limits)
open Selection.Threshold (Fiber)
open Axial (shifted)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {K : Family N Axial.width}
  {d t r : ℝ} {F W : ι → Observable} {Q : ℝ × ℕ × ι → Pair}

theorem moving (hu : Uniform l atTop N (fun z => averaged (Q z))) (ht : 0 < t)
    (hf : Test l N t F) {s : ℝ → ℝ} (hs : Tendsto s atTop atTop) :
    Tendsto (fun z => value F Q z.1 z.2 - value F Q (s z.1) z.2)
      (limits l atTop) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => eventually_curry_iff.mpr ?_)
  have he := hu t ht (ε/3) (by positivity)
  filter_upwards [he,hs.eventually he] with y hy hz
  obtain ⟨a,h₁,h₂⟩ := (hy.and hz).exists
  have hp : Tendsto Prod.snd ((atTop : Filter ℕ).curry l) l :=
    tendsto_snd.mono_left curry_le_prod
  filter_upwards [h₁,h₂,hp.eventually hf] with z h h' hF
  rw [Real.dist_eq,sub_zero]
  have hy' : |value F Q y z - value F Q a z| ≤ ε/3 := h _ hF
  have hz' : |value F Q (s y) z - value F Q a z| ≤ ε/3 := h' _ hF
  rw [abs_sub_comm] at hz'
  exact (abs_sub_le _ (value F Q a z) _).trans_lt
    ((add_le_add hy' hz').trans_lt (by linarith only [hε]))

variable {P : Fiber} [CompleteSpace P.E] {A : Frame P l} {G : Motion P} {v : P.E}

theorem Matched.equal (h : Matched A G v K d t r F W) (hr : 0 < r) (ht : 0 < t)
    (hk : PointField A (G.orbit d v) d K) (hn : Tendsto N l atTop)
    (hf : Test l N t F) (hw : Test l N (r*t) W)
    (hx : Represents l atTop Axial.width d (sample K) Q)
    (hy : Delete.Exterior.Represents l atTop (shifted N K d) d Q)
    (hu : Uniform l atTop N (fun z => averaged (Q z))) :
    Tendsto (fun z => value W Q z.1 z.2 - value F Q z.1 z.2)
      (limits l atTop) (𝓝 0) := by
  have hs : Tendsto (fun y : ℝ => r*y) atTop atTop := tendsto_id.const_mul_atTop hr
  have he := h.compare hr ht hk hn hf hw hx hy
  have hm : Tendsto (fun z => value W Q (r*z.1) z.2 - value F Q z.1 z.2)
      (limits l atTop) (𝓝 0) := nested tendsto_const_nhds he
  simpa only [sub_add_sub_cancel,zero_add] using
    (moving hu (mul_pos hr ht) hw hs).add hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase
end
