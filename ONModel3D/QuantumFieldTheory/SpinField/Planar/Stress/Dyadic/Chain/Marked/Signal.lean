module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Marked.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Derivative

/-! # Converting the physical magnetic channels to the common sensor formula -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory
namespace Marked

open Critical NonGaussian Scaling Filter
open Response (mesh mesh_val)
open scoped ContDiff Topology


open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Variation

variable {ν : Grid.Law} {z : Spacing → Spacing} {n r : ℕ} {h : ℝ}

theorem radial_profile (g : SpinGroup 3) (y : Point 2) :
    radial.profile 4 none g y = Response.Smoothing.kernel ((16 : ℝ) • y) := by
  change Response.Smoothing.kernel ((16 : ℝ) • Grid.turn g⁻¹ y) = _
  rw [← Grid.turn_smul]
  exact Response.Smoothing.kernel_radial (Grid.turn_radius _ _)

private theorem coordinate (hn : 0 < n) (hh : 0 < h) (v : Site) (x t : Point 2) :
    (16 : ℝ) • ((4 / span n h) • (Grid.embed v + t - (n : ℝ) • x)) =
      h⁻¹ • (position (mesh n) v - x + (mesh n).val • t) := by
  funext i
  simp only [span, Grid.embed, position, mesh_val hn, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
    smul_eq_mul]
  field_simp
  ring

private theorem window_eval (h : ℝ) (x : Point 2) :
    Response.Probe.window h x = (h ^ 3)⁻¹ * Response.Smoothing.kernel (h⁻¹ • x) := rfl

private theorem profile_eval (h : ℝ) (n : ℕ) (x : Point 2) :
    Response.Probe.profile (mesh n) h x =
      ∫ t in Response.Cell.cube, Response.Probe.window h (x + (mesh n).val • t) := rfl

theorem weight_eq (hν : IsFreeBoundaryState betaChi ν) (hn : 0 < n) (hh : 0 < h)
    (g : SpinGroup 3) (v : Site) (x : Point 2) :
    radial.weight ν 4 (span n h) g (height ν z n h) ((n : ℝ) • x) none v =
      h ^ 4 * (mesh n).val ^ 3 * (z (mesh n)).val *
        Response.Probe.profile (mesh n) h (position (mesh n) v - x) := by
  rw [Grid.Window.weight, height_identity hν hn hh, profile_eval]
  simp only [radial_profile, coordinate hn hh, window_eval]
  rw [integral_const_mul, amplitude]
  field_simp

theorem included {W : Grid.Window} {k ℓ u : ℝ} {p : Point 2} {g : SpinGroup 3}
    {b : Option Label} (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ) (hr : ‖p‖ + ℓ / 2 ≤ r)
    (v : Site) (hv : W.weight ν k ℓ g u p b v ≠ 0) : v ∈ box r := by
  rw [mem_box_norm, ← Grid.norm_embed]
  refine (norm_le_norm_sub_add _ p).trans ?_
  linarith only [W.weight_support hk hℓ hv, hr]

theorem signal_eq (hν : IsFreeBoundaryState betaChi ν) (hn : 0 < n) (hh : 0 < h)
    (hℓ : 4 ≤ span n h) (g : SpinGroup 3) (x : Point 2)
    (hr : ‖(n : ℝ) • x‖ + span n h / 2 ≤ r) :
    radial.channel ν r 4 (span n h) g (height ν z n h) ((n : ℝ) • x) none 0 =
      h ^ 4 • Response.Probe.signal z (mesh n) h x := by
  funext σ
  rw [radial.channel_eq_tsum (included le_rfl hℓ hr), Pi.smul_apply, smul_eq_mul,
    Response.Probe.signal, Response.Probe.sample, ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  rw [weight_eq hν hn hh]
  ring!

private theorem components (x : Point 2) (a : Label) :
    velocity (probe a) x = ∑ b, value (globalProbe x b) (probe a) • (probe b).1 := by
  have he := congrArg (LinearMap.fst ℝ (Point 2) (Point 2)) (basis_sum (locate x (probe a)))
  rw [map_sum] at he
  simpa only [local_value, map_smul, LinearMap.fst_apply, locate] using he.symm

theorem magnetic_derivative (z : Spacing → Spacing) (n : ℕ) (h : ℝ)
    (a : Label) (x : Point 2) (σ : SpinConfiguration 2) :
    HasDerivAt (fun t => h ^ 4 * Response.Probe.signal z (mesh n) h (pose 1 a t x) σ)
      (∑ b, value (globalProbe x b) (probe a) *
        (h ^ 4 * Response.Probe.moving z (mesh n) h x b σ)) 0 := by
  let f := fun y => Response.Probe.signal z (mesh n) h y σ
  have hs : ContDiff ℝ ∞ f := Response.Probe.sample_smooth z (mesh n)
    (Response.Probe.compact_profile (mesh n) h) σ
  have hp := pose_derivative 1 a x
  have hv : Response.Root.dilate 1 (probe a) = probe a := by simp [Response.Root.dilate]
  rw [hv] at hp

  have hd := ((hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hp).const_mul
    (h ^ 4)
  rw [pose_zero, components, map_sum, Finset.mul_sum] at hd
  refine hd.congr_deriv ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul, mul_left_comm]
  by_cases hb : b.1 = 0
  · simp only [probe, hb, ↓reduceIte, f, Response.Probe.signal_derivative, Response.Probe.moving]
  simp only [probe, hb, ↓reduceIte, map_zero, Response.Probe.moving, Pi.zero_apply]

def probePlan (ν : Grid.Law) (n r : ℕ) : Plan :=
  ⟨ν, radial, 4, n, 0, r⟩

def external (ν : Grid.Law) (z : Spacing → Spacing) (n : ℕ) (h : ℝ)
    (x : Point 2) (j : Fin 2) : Channel :=
  ⟨span n h, 1, if j = 0 then height ν z n h else 0, x, 0⟩

theorem signal_shift (hν : IsFreeBoundaryState betaChi ν) (hn : 0 < n) (hh : 0 < h)
    (hℓ : 4 ≤ span n h) (a : Label) (x : Point 2) (j : Fin 2) (t : ℝ)
    (hr : ‖(n : ℝ) • pose 1 a t x‖ + span n h / 2 ≤ r) :
    (probePlan ν n r).signal ((external ν z n h x j).shift a t) =
      if j = 0 then h ^ 4 • Response.Probe.signal z (mesh n) h (pose 1 a t x) else 0 := by
  by_cases hj : j = 0
  · simp only [probePlan, Channel.shift, external, Plan.signal, Plan.center, zero_add,
      hj, ↓reduceIte]
    exact signal_eq hν hn hh hℓ (spin a t * 1) (pose 1 a t x) hr
  funext σ
  simp [probePlan, Channel.shift, external, Plan.signal, hj, Grid.Window.channel, Signal.field,
    Grid.Window.weight]

theorem signal_initial (hν : IsFreeBoundaryState betaChi ν) (hn : 0 < n) (hh : 0 < h)
    (hℓ : 4 ≤ span n h) (x : Point 2) (j : Fin 2)
    (hr : ‖(n : ℝ) • x‖ + span n h / 2 ≤ r) :
    (probePlan ν n r).signal (external ν z n h x j) =
      if j = 0 then h ^ 4 • Response.Probe.signal z (mesh n) h x else 0 := by
  simpa only [Channel.shift_zero, pose_zero] using
    signal_shift (z := z) hν hn hh hℓ (0,0) x j 0
      (r := r) (by rwa [pose_zero])

private theorem path_initial (P : Plan) {C : Channel} (hc : 0 < C.length)
    (a : Label) (σ : SpinConfiguration 2) :
    HasDerivAt (fun t => P.signal (C.shift a t) σ) (P.first C a σ) 0 := by
  have hd := (P.signalPath C a).diff 0 σ
  have he : (fun t => (P.signalPath C a).val t σ) = fun t => P.signal (C.shift a t) σ :=
    funext fun t => congrFun (P.signalPath_val hc a t) σ
  rw [he, P.signalPath_vel hc, Channel.shift_zero] at hd
  exact hd

private theorem angle_room (a : Label) (x : Point 2)
    (hr : ‖(n : ℝ) • x‖ + span n h / 2 < r) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ‖(n : ℝ) • pose 1 a t x‖ + span n h / 2 < r := by
  have ht := (pose_derivative 1 a x).continuousAt
  have hb : ContinuousAt (fun t : ℝ => ‖(n : ℝ) • pose 1 a t x‖ + span n h / 2) 0 :=
    (ht.const_smul (n : ℝ)).norm.add continuousAt_const
  have he : ‖(n : ℝ) • pose 1 a 0 x‖ + span n h / 2 < r := by rwa [pose_zero]
  exact hb.eventually (gt_mem_nhds he)

private theorem first_mark (z : Spacing → Spacing) (n : ℕ) (h : ℝ) (x : Point 2)
    (j : Fin 2) (a : Label) (σ : SpinConfiguration 2) :
    HasDerivAt (fun t => (if j = 0 then h ^ 4 • Response.Probe.signal z (mesh n) h (pose 1 a t x)
      else (0 : Observable)) σ)
      (∑ b, value (globalProbe x b) (probe a) *
        (if j = 0 then h ^ 4 • Response.Probe.moving z (mesh n) h x b else (0 : Observable)) σ)
      0 := by
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    exact magnetic_derivative z n h a x σ
  simp only [hj, ↓reduceIte, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  exact hasDerivAt_const _ _

theorem first_initial (hν : IsFreeBoundaryState betaChi ν) (hn : 0 < n) (hh : 0 < h)
    (hℓ : 4 ≤ span n h) (x : Point 2) (j : Fin 2) (a : Label)
    (hr : ‖(n : ℝ) • x‖ + span n h / 2 < r) (σ : SpinConfiguration 2) :
    (probePlan ν n r).first (external ν z n h x j) a σ =
      ∑ b, value (globalProbe x b) (probe a) *
        (if j = 0 then h ^ 4 • Response.Probe.moving z (mesh n) h x b else (0 : Observable)) σ := by

  have hd := path_initial (probePlan ν n r) (C := external ν z n h x j) (span_pos hn hh) a σ
  have eq : (fun t => (probePlan ν n r).signal ((external ν z n h x j).shift a t) σ) =ᶠ[𝓝 0]
      fun t => (if j = 0 then h ^ 4 • Response.Probe.signal z (mesh n) h (pose 1 a t x)
        else (0 : Observable)) σ := by
    filter_upwards [angle_room a x hr] with t hu
    exact congrFun (signal_shift (z := z) hν hn hh hℓ a x j t hu.le) σ
  exact hd.deriv.symm.trans (eq.deriv_eq.trans (first_mark z n h x j a σ).deriv)

end Marked

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
