module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Varied
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Rotation.Table

/-! Rotating a list of distinct thermal sensors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Rotation

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

open Grid (Window embed)
open Real
variable {β : ℝ}

namespace Sensor
open Stress.Fixed.Construction.Mesh.Rotation.Sensor

variable {S : Sensor} (W : Grid.Window) {ν : Grid.Law} {k R N : ℝ}

theorem Wide.bound (hs : S.Wide R N) (h : Control β ν R N) (hR : 8 ≤ R)
    (hk : 4 ≤ k) (hc : cost W k ≤ exp N) : WindowBound N (S.profile W ν R k) := by
  have he : 100 ≤ exp N := by linarith [h.large, add_one_le_exp N]
  exact Sensor.bound S W h.free h.pos (hs.length_ge hR) hs.lower hs.height hk hc
    (by nlinarith [hs.center, hs.upper])

theorem Wide.moved (hs : S.Wide R N) (h : Control β ν R N) (hR : 8 ≤ R)
    (hk : 4 ≤ k) (hc : cost W k ≤ exp N) (g : StatisticalMechanics.PhaseDiagram.SpinGroup 3)
    {v : Point 2} (hv : ‖v‖ ≤ 1) :
    WindowBound N ((S.move g v).profile W ν R k) := by
  have he : 100 ≤ exp N := by linarith [h.large, add_one_le_exp N]
  refine Sensor.bound (S.move g v) W h.free h.pos (hs.length_ge hR) hs.lower hs.height hk hc ?_
  change ‖Grid.turn g S.center + v‖ + S.length ≤ _
  nlinarith [hs.center, hs.upper, Grid.turn_le g S.center, norm_add_le (Grid.turn g S.center) v]

end Sensor

variable {ν : Grid.Law} {R N : ℝ} {m : ℕ} {I : Type*}

theorem Control.varied_small_motion (h : Control β ν R N) (hR : exp (2*N^5) ≤ R)
    (hq : PlaneBound ν R N m) (hm : (m:ℝ) ≤ 2*N) (W : I → Grid.Window)
    {k : I → ℝ} (hk : ∀ i, 4 ≤ k i) (hc : ∀ i, Sensor.cost (W i) (k i) ≤ exp N)
     {S : I → Sensor}
    (hs : ∀ i, (S i).Wide R N) (g : StatisticalMechanics.PhaseDiagram.SpinGroup 3) {v : Point 2} (hv : ‖v‖ ≤ 1) :
    Chain.Report.Moments ν (fun i => ((S i).move g v).signal (W i) ν (k i))
      (fun i => (S i).signal (W i) ν (k i)) m (exp (-(N^4))) := by
  have ht := h.length_ge hR
  have hf (i) := Sensor.Wide.bound (W i) (hs i) h ht (hk i) (hc i)
  have hj (i) := Sensor.Wide.moved (W i) (hs i) h ht (hk i) (hc i) g hv
  have hu (i) : WindowBound N (Rotation.rotate g ((S i).profile (W i) ν R (k i))) := by
    rw [← Sensor.profile_move]
    exact Sensor.Wide.moved (W i) (hs i) h ht (hk i) (hc i) g (by simp)
  have hd (i x) :
      |((S i).move g v).profile (W i) ν R (k i) x - Rotation.rotate g ((S i).profile (W i) ν R (k i)) x| ≤ exp N / R :=
    (Sensor.profile_sub (W i) h.free h.pos ((hs i).length_ge ht) (hs i).lower
      (hs i).height (hk i) g hv x).trans (div_le_div_of_nonneg_right (hc i) h.pos.le)
  simp only [fun i => Sensor.signal_eq_read ((S i).move g v) (W i) h.free h.pos (hj i).integrable,
    fun i => Sensor.signal_eq_read (S i) (W i) h.free h.pos (hf i).integrable]
  exact h.perturbed_moments hR hq hm hf hj g hu hd (fun i => (S i).label)

/-- Positions and orientations of the individual sensors are independent.
The motion applied to them is common and the translation is unrestricted. -/
theorem Control.varied_moments (h : Control β ν R N) (hR : exp (2*N^5) ≤ R)
    (hq : PlaneBound ν R N m) (hm : (m:ℝ) ≤ 2*N) (W : I → Grid.Window)
    {k : I → ℝ} (hk : ∀ i, 4 ≤ k i) (hc : ∀ i, Sensor.cost (W i) (k i) ≤ exp N)
     {S : I → Sensor}
    (hs : ∀ i, (S i).Wide R N) (g : StatisticalMechanics.PhaseDiagram.SpinGroup 3) (v : Point 2) :
    Chain.Report.Moments ν (fun i => ((S i).move g v).signal (W i) ν (k i))
      (fun i => (S i).signal (W i) ν (k i)) m (exp (-(N^4))) := by
  let u := site 1 v
  have hv : ‖v - Grid.embed u‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
    simpa only [one_mul, Grid.embed, u] using (site_error 1 v i).trans (by norm_num : (1:ℝ)/2 ≤ 1)
  intro n hn i
  have he := (Posterior.shift_preserving h.free u).integral_comp'
    (fun σ => ∏ j, ((S (i j)).move g (v - Grid.embed u)).signal (W (i j)) ν (k (i j)) σ)
  simp only [Sensor.signal_shift] at he
  rw [he]
  exact h.varied_small_motion hR hq hm W hk hc hs g hv n hn i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation
end
