module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Chart
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.FramesHankel
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Smear
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Delayed
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.AngularRigidity
import Mathlib.Tactic.FieldSimp

/-! Rotation invariance of a single varying-temperature displacement
limit. For fixed delay, the mass of the spectral packet is read from
the value at the axis. The inverse-cube lattice bound suffices for the
angular charts, even without an inverse-distance estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open Decay.Flat OrderedPhase OrderedPhase.Rotation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinatePacketTransverse planeRotation planeRotation_orthogonal)
open scoped Topology

variable {D : ℝ} {P : FieldLaw 2}

theorem pairDensity_limit {b : ℕ → Band} {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (hl : HasFieldLimit atTop (fun i => row (b i) (u i)) P)
    (z : Point 2) (hz : z ≠ 0) :
    Tendsto (fun i => pairDensity (b i) (u i) z) atTop (𝓝 (Reheat.kernel P z / 2)) := by
  have ht : Tendsto (fun i => Stress.position (mesh (u i)) (index (scale (u i)) z)) atTop
      (𝓝 z) := (tendsto_snap (grows hu) z).congr fun i => (snap_position (u i) z).symm
  exact (point_limit hu hl hz (x := fun i => index (scale (u i)) z) ht).div_const 2

theorem InWindow.kernel_bound (h : InWindow D P) {z : Point 2} (hz : z ≠ 0) :
    Reheat.kernel P z / 2 ≤ gridDecayConstant * ((‖z‖ / 2)⁻¹ ^ 3 + (‖z‖ / 2)⁻¹) / 2 := by
  obtain ⟨b, u, hu, _, hl⟩ := h
  have hp := norm_pos_iff.mpr hz
  apply le_of_tendsto (pairDensity_limit hu hl z hz)
  filter_upwards [(tendsto_snap (grows hu) z).norm.eventually_const_le (half_lt_self hp)] with i hi
  exact pairDensity_bound _ _ (half_pos hp) hi

private theorem kernel_axis_lt (h : InWindow D P) (i : Fin 3) {d : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1) :
    Reheat.kernel P (d • OrderedPhase.Rotation.axis i) / 2 < (5 * gridDecayConstant + 1) / d ^ 3 := by
  have he : ‖d • OrderedPhase.Rotation.axis i‖ = d := by
    simp [OrderedPhase.Rotation.axis, norm_smul, Pi.norm_single, Real.norm_of_nonneg hd.le]
  have hb := h.kernel_bound (z := d • OrderedPhase.Rotation.axis i) (norm_pos_iff.mp (he.symm ▸ hd))
  rw [he] at hb
  refine hb.trans_lt ?_
  have hC := gridDecayConstant_pos
  have hs : d ^ 2 ≤ 1 := pow_le_one₀ hd.le hd'
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hs hC.le]

theorem InWindow.packetLimit (h : InWindow D P) :
    HasPacketLimit (fun z => Reheat.kernel P z / 2) := by
  have hC := gridDecayConstant_pos
  refine ⟨5 * gridDecayConstant + 1, by positivity, ?_⟩
  intro i d hd hd'
  let r : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have hp (n) : 0 < r n := by unfold r; positivity
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs := h.stationary
  obtain ⟨_, _, _, _, hl⟩ := id h
  have he : ‖d • OrderedPhase.Rotation.axis i‖ = d := by
    simp [OrderedPhase.Rotation.axis, norm_smul, Pi.norm_single, Real.norm_of_nonneg hd.le]
  have hn : d • OrderedPhase.Rotation.axis i ≠ 0 := norm_pos_iff.mp (by rw [he]; exact hd)
  have hm := (h.smoothed_limit hp ht hn).eventually_le_const (kernel_axis_lt h i hd hd')
  have h₈ : Tendsto (fun n => 8 * r n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul 8
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp ((h₈.eventually_le_const hd).and hm)
  have hspec (n : ℕ) := exists_cone_spectrum
    (C := smoothed (fieldPair P first) (r (n+n₀)) (hp _))
    (h.continuous_smear_all (cubicBump (r (n+n₀)) (hp _)))
    (bounded_smear hs (fun k g => (hl.2 k g).1) _) i d
    (smoothed_axis_hankel hs i (h.axis i) (hp _) (h₀ (n+n₀) (Nat.le_add_left _ _)).1)
    (fun j hij => smoothed_plus_hankel hs i j hij (h.negativeDiagonal i j hij) (hp _)
      (h₀ (n+n₀) (Nat.le_add_left _ _)).1)
    (fun j hij => smoothed_minus_hankel hs i j hij (h.diagonal i j hij) (hp _)
      (h₀ (n+n₀) (Nat.le_add_left _ _)).1)
  choose σ hσ hmass hv using hspec
  refine ⟨σ, hσ, fun n => (hmass n).le.trans (h₀ (n+n₀) (Nat.le_add_left _ _)).2, ?_⟩
  intro t ht' y
  let z := (d+t) • OrderedPhase.Rotation.axis i + coordinatePacketTransverse i y
  have hz : z ≠ 0 := by
    intro he'
    have h₁ : z i = d+t := by simp [z,OrderedPhase.Rotation.axis]
    rw [he', Pi.zero_apply] at h₁
    linarith
  have hh := (h.smoothed_limit hp ht hz).comp (tendsto_add_atTop_nat n₀)
  have hh' := (Complex.continuous_ofReal.tendsto (Reheat.kernel P z / 2)).comp hh
  refine hh'.congr fun n => ?_
  simp only [Function.comp_apply, hv n t ht'.le y, z]

theorem InWindow.angular (h : InWindow D P) :
    ∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.transpose * Q = 1 → Q.det = 1 →
      ∀ z : Point 2, Reheat.kernel P (Q.mulVec z) / 2 = Reheat.kernel P z / 2 := by
  refine h.packetLimit.angularCharts.rotation ?_
  intro i j hij x
  by_cases hx : x = 0
  · simp [hx]
  let Q := planeRotation i j (Real.pi / 2)
  have hne : Q.mulVec x ≠ 0 := by
    intro hzero
    have hQ : Q.transpose * Q = 1 := planeRotation_orthogonal hij _
    have hz := congrArg Q.transpose.mulVec hzero
    rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec, Matrix.mulVec_zero] at hz
    exact hx hz
  let r : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have hp (n) : 0 < r n := by unfold r; positivity
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_nhds_unique_of_eventuallyEq (h.smoothed_limit hp ht hne) (h.smoothed_limit hp ht hx)
    (Eventually.of_forall fun n => smoothed_quarter h.cubic _ (hp n) i j hij x)

theorem InWindow.kernel_rotation (h : InWindow D P) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) (hd : Q.det = 1) (z : Point 2) :
    Reheat.kernel P (Q.mulVec z) = Reheat.kernel P z := by
  linarith only [h.angular Q hQ hd z]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
