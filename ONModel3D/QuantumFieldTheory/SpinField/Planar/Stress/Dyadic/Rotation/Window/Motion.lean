module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Perturb

/-! # The sub-cell part of a rigid motion -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

open Grid (Window embed)
open Real

namespace Sensor

variable {S : Sensor} (W : Window) {ν : Law} {k R N : ℝ}

/-- Residual translations of norm at most one need only the first
derivative of the template. The lattice center can be arbitrary. -/
theorem profile_sub (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (hℓ : 4 ≤ S.length) (hr : R ≤ 2 * S.length) (hu : S.height ≤ 2)
    (hk : 4 ≤ k) (g : SpinGroup 3) {v : Point 2} (hv : ‖v‖ ≤ 1) (x : Point 2) :
    |(S.move g v).profile W ν R k x - rotate g (S.profile W ν R k) x| ≤ cost W k / R := by
  let y := turn g S.center
  let A := turn (g * S.frame)⁻¹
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
  have hG := S.gain_bound hν hR hℓ hr hu k
  rw [← mul_sub, abs_mul, abs_of_nonneg hG.1, ← Real.norm_eq_abs, cost,
    mul_div_assoc, mul_assoc _ W.bound]
  have hi := inflation_pos
  exact mul_le_mul hG.2 ((W.lipschitz _ _).trans (mul_le_mul_of_nonneg_left hm W.bound_pos.le))
    (norm_nonneg _) (by positivity)

theorem Valid.length_ge (hs : S.Valid R N) (hR : 8 ≤ R) : 4 ≤ S.length :=
  by linarith only [hR, hs.lower]

theorem Valid.bound (hs : S.Valid R N) (h : Control ν R N) (hR : 8 ≤ R)
    (hk : 4 ≤ k) (hc : cost W k ≤ exp N) : WindowBound N (S.profile W ν R k) := by
  have he : 100 ≤ exp N := by linarith [h.large, add_one_le_exp N]
  exact S.bound W h.free h.pos (hs.length_ge hR) hs.lower hs.height hk hc
    (by nlinarith [hs.center, hs.upper])

theorem Valid.moved (hs : S.Valid R N) (h : Control ν R N) (hR : 8 ≤ R)
    (hk : 4 ≤ k) (hc : cost W k ≤ exp N) (g : SpinGroup 3)
    {v : Point 2} (hv : ‖v‖ ≤ 1) :
    WindowBound N ((S.move g v).profile W ν R k) := by
  have he : 100 ≤ exp N := by linarith [h.large, add_one_le_exp N]
  refine (S.move g v).bound W h.free h.pos (hs.length_ge hR) hs.lower hs.height hk hc ?_
  change ‖turn g S.center + v‖ + S.length ≤ _
  nlinarith [hs.center, hs.upper, Grid.turn_le g S.center, norm_add_le (turn g S.center) v]

end Sensor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
