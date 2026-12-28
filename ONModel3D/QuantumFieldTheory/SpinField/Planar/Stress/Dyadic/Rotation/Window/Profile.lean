module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Scale

/-! # Converting one actual channel to a bounded macroscopic window -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

open Grid (Window embed normalization)

namespace Sensor

variable (S : Sensor) (W : Window) {ν : Law} {k R N : ℝ}

def gain (ν : Law) (R k : ℝ) : ℝ :=
  Real.sqrt S.height * Real.sqrt (k^3) * factor ν R S.length

def profile (ν : Law) (R k : ℝ) : Weight := fun x =>
  S.gain ν R k * W.profile k none S.frame ((k/S.length) • (R • x - S.center))

theorem continuous_profile (ν : Law) (R k : ℝ) : Continuous (S.profile W ν R k) := by
  have hc : Continuous (fun x : Point 2 =>
      (S.frame, (k/S.length) • (R • x - S.center))) := by fun_prop
  exact continuous_const.mul ((W.continuous_profile k none).comp hc)

theorem coefficient_profile (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (k : ℝ) (z : Site) :
    coefficient ν R (S.profile W ν R k) z =
      W.weight ν k S.length S.frame S.height S.center none z := by
  simp only [coefficient, profile, Grid.Window.weight, smul_inv_smul₀ hR.ne', integral_const_mul]
  have hm := normalization_pos hν hR
  unfold gain factor
  field_simp

theorem signal_eq_read (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (hi : Integrable (S.profile W ν R k)) :
    S.signal W ν k = read ν R (S.profile W ν R k) S.label := by
  funext σ
  rw [read_eq ν hR hi]
  simp only [signal, S.coefficient_profile W hν hR]

theorem profile_move (ν : Law) (R k : ℝ) (g : SpinGroup 3) :
    (S.move g 0).profile W ν R k = rotate g (S.profile W ν R k) := by
  funext x
  simp only [profile, move, gain, Grid.Window.profile, mul_inv_rev, Grid.turn_mul,
    Grid.turn_smul, Grid.turn_sub, add_zero, Grid.turn_inv, rotate, Function.comp_apply]

theorem gain_bound (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (hℓ : 4 ≤ S.length) (hr : R ≤ 2 * S.length) (hu : S.height ≤ 2) (k : ℝ) :
    0 ≤ S.gain ν R k ∧ S.gain ν R k ≤ 2 * Real.sqrt (k^3) * inflation := by
  have hf := factor_pos hν hR (by linarith : 0 < S.length)
  have hs : Real.sqrt S.height ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two, by linarith⟩
  unfold gain
  exact ⟨by positivity, mul_le_mul (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _))
    (factor_le hν hR hℓ hr) hf.le (by positivity)⟩

/-- A fixed bound per template, independent of the actual channel length. -/
def cost (k : ℝ) : ℝ :=
  2 * Real.sqrt (k^3) * inflation * W.bound * (4*k)

theorem profile_bound (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (hℓ : 4 ≤ S.length) (hr : R ≤ 2 * S.length) (hu : S.height ≤ 2)
    (hk : 4 ≤ k) (x : Point 2) : |S.profile W ν R k x| ≤ cost W k := by
  have hG := S.gain_bound hν hR hℓ hr hu k
  have hW := W.bound_pos
  have hi := inflation_pos
  rw [profile, abs_mul, abs_of_nonneg hG.1, cost, mul_assoc _ W.bound]
  refine mul_le_mul hG.2 ?_ (abs_nonneg _) (by positivity)
  exact (W.profile_bound (by linarith : 1 ≤ k) _ _ _).trans
    (mul_le_mul_of_nonneg_left (by linarith) hW.le)

theorem bound (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (hℓ : 4 ≤ S.length) (hr : R ≤ 2 * S.length) (hu : S.height ≤ 2) (hk : 4 ≤ k)
    (hc : cost W k ≤ Real.exp N) (hz : ‖S.center‖ + S.length ≤ R * Real.exp N) :
    WindowBound N (S.profile W ν R k) := by
  refine ⟨(S.continuous_profile W ν R k).measurable,
    fun x => (S.profile_bound W hν hR hℓ hr hu hk x).trans hc, fun x hx => ?_⟩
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
