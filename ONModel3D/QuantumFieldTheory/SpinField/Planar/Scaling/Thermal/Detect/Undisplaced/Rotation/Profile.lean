module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Rotation.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Rotation.Moment

/-! Moments of smeared profiles and their motion. -/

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

open Grid (Window embed normalization)

namespace Sensor
open Stress.Fixed.Construction.Mesh.Rotation.Sensor

variable (S : Sensor) (W : Grid.Window) {ν : Grid.Law} {k R N : ℝ}

theorem coefficient_profile (hν : Row β ν) (hR : 0 < R)
    (k : ℝ) (z : Site) :
    Mesh.Rotation.coefficient ν R (S.profile W ν R k) z =
      W.weight ν k S.length S.frame S.height S.center none z := by
  simp only [Mesh.Rotation.coefficient, profile, Grid.Window.weight, smul_inv_smul₀ hR.ne', integral_const_mul]
  have hm := normalization_pos hν hR
  unfold gain factor
  field_simp

theorem signal_eq_read (hν : Row β ν) (hR : 0 < R)
    (hi : Integrable (S.profile W ν R k)) :
    S.signal W ν k = Rotation.read ν R (S.profile W ν R k) S.label := by
  funext σ
  rw [read_eq ν hR hi]
  simp only [signal, (Sensor.coefficient_profile S) W hν hR]

theorem gain_bound (hν : Row β ν) (hR : 0 < R)
    (hℓ : 4 ≤ S.length) (hr : R ≤ 2 * S.length) (hu : S.height ≤ 2) (k : ℝ) :
    0 ≤ S.gain ν R k ∧ S.gain ν R k ≤ 2 * Real.sqrt (k^3) * inflation := by
  have hf := factor_pos hν hR (by linarith : 0 < S.length)
  have hs : Real.sqrt S.height ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two, by linarith⟩
  unfold gain
  exact ⟨by positivity, mul_le_mul (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _))
    (factor_le hν hR hℓ hr) hf.le (by positivity)⟩

theorem profile_bound (hν : Row β ν) (hR : 0 < R)
    (hℓ : 4 ≤ S.length) (hr : R ≤ 2 * S.length) (hu : S.height ≤ 2)
    (hk : 4 ≤ k) (x : Point 2) : |S.profile W ν R k x| ≤ cost W k := by
  have hG := (Sensor.gain_bound S) hν hR hℓ hr hu k
  have hW := W.bound_pos
  have hi := inflation_pos
  rw [profile, abs_mul, abs_of_nonneg hG.1, cost, mul_assoc _ W.bound]
  refine mul_le_mul hG.2 ?_ (abs_nonneg _) (by positivity)
  exact (W.profile_bound (by linarith : 1 ≤ k) _ _ _).trans
    (mul_le_mul_of_nonneg_left (by linarith) hW.le)

theorem bound (hν : Row β ν) (hR : 0 < R)
    (hℓ : 4 ≤ S.length) (hr : R ≤ 2 * S.length) (hu : S.height ≤ 2) (hk : 4 ≤ k)
    (hc : cost W k ≤ Real.exp N) (hz : ‖S.center‖ + S.length ≤ R * Real.exp N) :
    WindowBound N (S.profile W ν R k) := by
  refine ⟨(S.continuous_profile W ν R k).measurable,
    fun x => ((Sensor.profile_bound S) W hν hR hℓ hr hu hk x).trans hc, fun x hx => ?_⟩
  by_contra h
  have hs := W.profile_support _ _ _ (mul_ne_zero_iff.mp h).2
  have ht : 0 < S.length := by linarith
  have hp : 0 < k := by linarith
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ k/S.length),
    div_mul_eq_mul_div, div_le_iff₀ ht, one_mul] at hs
  have hv : ‖R • x - S.center‖ ≤ S.length :=
    (le_mul_of_one_le_left (norm_nonneg _) (by linarith : 1 ≤ k)).trans hs
  apply hx
  rw [mem_cube_iff, ← mul_le_mul_iff_right₀ hR, ← Real.norm_of_nonneg hR.le, ← norm_smul,
    Real.norm_of_nonneg hR.le]
  exact (norm_le_norm_sub_add _ S.center).trans (by linarith)

end Sensor

end

section

variable {β : ℝ}

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

open Grid (Window embed)
open Real

namespace Sensor
open Stress.Fixed.Construction.Mesh.Rotation.Sensor

variable {S : Sensor} (W : Grid.Window) {ν : Grid.Law} {k R N : ℝ}

/-- Residual translations of norm at most one need only the first
derivative of the template. The lattice center can be arbitrary. -/
theorem profile_sub (hν : Row β ν) (hR : 0 < R)
    (hℓ : 4 ≤ S.length) (hr : R ≤ 2 * S.length) (hu : S.height ≤ 2)
    (hk : 4 ≤ k) (g : StatisticalMechanics.PhaseDiagram.SpinGroup 3) {v : Point 2} (hv : ‖v‖ ≤ 1) (x : Point 2) :
    |(S.move g v).profile W ν R k x - Rotation.rotate g (S.profile W ν R k) x| ≤ cost W k / R := by
  let y := Grid.turn g S.center
  let A := Grid.turn (g * S.frame)⁻¹
  let d := k/S.length
  let a := d • (R • x - (y+v))
  let b := d • (R • x - (y+0))
  have hl : 0 < S.length := by linarith
  have ht : 0 < k := by linarith
  have hd : 0 < d := div_pos ht hl
  have ha : a-b = d • (-v) := by
    unfold a b
    rw [← smul_sub, add_zero]
    congr 1
    abel
  have hm : ‖A a - A b‖ ≤ (4*k)/R := by
    unfold A
    rw [← Grid.turn_sub, ha]
    refine (Grid.turn_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hd.le, norm_neg]
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hd.le hv) zero_le_two).trans ?_
    rw [show d = k/S.length from rfl, ← mul_div_assoc, div_le_div_iff₀ hl hR]
    nlinarith
  rw [← S.profile_move W ν R k g]
  change |S.gain ν R k * W.value (A a) - S.gain ν R k * W.value (A b)| ≤ _
  have hG := (Sensor.gain_bound S) hν hR hℓ hr hu k
  rw [← mul_sub, abs_mul, abs_of_nonneg hG.1, ← Real.norm_eq_abs, cost,
    mul_div_assoc, mul_assoc _ W.bound]
  have hi := inflation_pos
  exact mul_le_mul hG.2 ((W.lipschitz _ _).trans (mul_le_mul_of_nonneg_left hm W.bound_pos.le))
    (norm_nonneg _) (by positivity)

theorem Valid.bound (hs : S.Valid R N) (h : Control β ν R N) (hR : 8 ≤ R)
    (hk : 4 ≤ k) (hc : cost W k ≤ exp N) : WindowBound N (S.profile W ν R k) := by
  have he : 100 ≤ exp N := by linarith [h.large, add_one_le_exp N]
  exact (Sensor.bound S) W h.free h.pos (hs.length_ge hR) hs.lower hs.height hk hc
    (by nlinarith [hs.center, hs.upper])

theorem Valid.moved (hs : S.Valid R N) (h : Control β ν R N) (hR : 8 ≤ R)
    (hk : 4 ≤ k) (hc : cost W k ≤ exp N) (g : StatisticalMechanics.PhaseDiagram.SpinGroup 3)
    {v : Point 2} (hv : ‖v‖ ≤ 1) :
    WindowBound N ((S.move g v).profile W ν R k) := by
  have he : 100 ≤ exp N := by linarith [h.large, add_one_le_exp N]
  refine (Sensor.bound (S.move g v)) W h.free h.pos (hs.length_ge hR) hs.lower hs.height hk hc ?_
  change ‖Grid.turn g S.center + v‖ + S.length ≤ _
  nlinarith [hs.center, hs.upper, Grid.turn_le g S.center, norm_add_le (Grid.turn g S.center) v]

end Sensor

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation
end
