module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Posterior.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Rotation.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Rotation.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Rotation.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Channel

/-! Sensors and small motions of a table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Rotation

section

variable {β : ℝ}

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

open Grid (Window embed)
open Real
variable {ν : Grid.Law} {k R N : ℝ} {m : ℕ} {I : Type*}

theorem Control.length_ge (h : Control β ν R N) (hR : exp (2*N^5) ≤ R) : 8 ≤ R := by
  have hn := h.large
  have hq := le_self_pow₀ (by linarith : 1 ≤ N) (by decide : (5:ℕ) ≠ 0)
  linarith [add_one_le_exp (2*N^5)]

theorem Control.small_motion (h : Control β ν R N) (hR : exp (2*N^5) ≤ R)
    (hq : PlaneBound ν R N m) (hm : (m:ℝ) ≤ 2*N) (W : Grid.Window)
    (hk : 4 ≤ k) (hc : Sensor.cost W k ≤ exp N) {S : I → Sensor}
    (hs : ∀ i, (S i).Valid R N) (g : StatisticalMechanics.PhaseDiagram.SpinGroup 3) {v : Point 2} (hv : ‖v‖ ≤ 1) :
    Chain.Report.Moments ν (fun i => ((S i).move g v).signal W ν k)
      (fun i => (S i).signal W ν k) m (exp (-(N^4))) := by
  have ht := h.length_ge hR
  have hf (i) := Sensor.Valid.bound W (hs i) h ht hk hc
  have hj (i) := Sensor.Valid.moved W (hs i) h ht hk hc g hv
  have hu (i) : WindowBound N (Rotation.rotate g ((S i).profile W ν R k)) := by
    rw [← Sensor.profile_move]
    exact Sensor.Valid.moved W (hs i) h ht hk hc g (by simp)
  have hd (i x) :
      |((S i).move g v).profile W ν R k x - Rotation.rotate g ((S i).profile W ν R k) x| ≤ exp N / R :=
    (Sensor.profile_sub W h.free h.pos ((hs i).length_ge ht) (hs i).lower
      (hs i).height hk g hv x).trans (div_le_div_of_nonneg_right hc h.pos.le)
  simp only [fun i => (Sensor.signal_eq_read ((S i).move g v)) W h.free h.pos (hj i).integrable,
    fun i => (Sensor.signal_eq_read (S i)) W h.free h.pos (hf i).integrable]
  exact h.perturbed_moments hR hq hm hf hj g hu hd (fun i => (S i).label)

/-- Positions and orientations of the individual sensors are independent.
The motion applied to them is common and the translation is unrestricted. -/
theorem Control.sensor_moments (h : Control β ν R N) (hR : exp (2*N^5) ≤ R)
    (hq : PlaneBound ν R N m) (hm : (m:ℝ) ≤ 2*N) (W : Grid.Window)
    (hk : 4 ≤ k) (hc : Sensor.cost W k ≤ exp N) {S : I → Sensor}
    (hs : ∀ i, (S i).Valid R N) (g : StatisticalMechanics.PhaseDiagram.SpinGroup 3) (v : Point 2) :
    Chain.Report.Moments ν (fun i => ((S i).move g v).signal W ν k)
      (fun i => (S i).signal W ν k) m (exp (-(N^4))) := by
  let u := site 1 v
  have hv : ‖v - Grid.embed u‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
    simpa only [one_mul, Grid.embed, u] using (site_error 1 v i).trans (by norm_num : (1:ℝ)/2 ≤ 1)
  intro n hn i
  have he := (Posterior.shift_preserving h.free u).integral_comp'
    (fun σ => ∏ j, ((S (i j)).move g (v - Grid.embed u)).signal W ν k σ)
  simp only [Sensor.signal_shift] at he
  rw [he]
  exact h.small_motion hR hq hm W hk hc hs g hv n hn i

end

section

variable {β : ℝ}

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

open Grid (Window embed)

namespace Sensor
open Stress.Fixed.Construction.Mesh.Rotation.Sensor

variable (S : Sensor) (W : Grid.Window) {ν : Grid.Law} {k R N : ℝ}

theorem controlled (hν : Row β ν) (hk : 4 ≤ k)
    (hℓ : 4 ≤ S.length) (hu : S.height ≤ 2) :
    Posterior.Controlled ν (Signal.rate (27 * W.price k ^ 2)) (max 2 (27 * W.price k ^ 2))
      (S.signal W ν k) := by
  obtain ⟨r, hr⟩ := S.exists_cutoff W ν hk hℓ
  rw [S.signal_eq W hr]
  exact (Grid.Window.controlled_channel W) hν hk hℓ hu (Or.inl rfl) _ _ _ _

end Sensor

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation
end
