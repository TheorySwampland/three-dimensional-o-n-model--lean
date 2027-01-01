module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Carry.Velocity
import Mathlib.Tactic.Ring

/-! Differentiate the moving logarithmic profile together
with a transported direction. The short inverse motion moves
the spatial argument and changes the logarithm by its scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Carry

variable {t s r u v h : ℝ} {q z x y : Point 2}

theorem carry (t u h r : ℝ) (x y : Point 2) (hs : 0 < s)
    (hp : 0 < specialDenom ((-v) • b t s x) y) :
    along t s h x (u+v) r y =
      along t s h x u r (specialMap ((-v) • b t s x) y) +
        log (specialDenom ((-v) • b t s x) y) := by
  obtain ⟨z,rfl⟩ : ∃ z, y = chartScale t s x • z :=
    ⟨(chartScale t s x)⁻¹ • y,(smul_inv_smul₀ (chartScale_pos t hs x).ne' y).symm⟩
  rw [physical_denominator t hs] at hp
  rw [physical_denominator t hs,physical_path t hs,← mapped]
  simp only [Source.Lattice.along,Pi.add_apply,Pi.smul_apply,smul_eq_mul,show u+v=u-(-v) by ring,
    carried_length t hs hp,carried_sensor t h hs hp]
  ring

def generator (c : Point 2) (L : Point 2 → ℝ) (y : Point 2) :=
  scale c y - fderiv ℝ L y (speed c y)

theorem generator_deriv (hs : 0 < s) (hh : 0 < h) (hp : h ≤ ‖atPoint s x‖)
    (t u r : ℝ) (y : Point 2) :
    HasDerivAt (fun w => along t s h x w r y)
      (generator (b t s x) (along t s h x u r) y) u := by
  let c := b t s x
  have hd : DifferentiableAt ℝ (along t s h x u r) y :=
    ((length_smooth t hs.le x u).add
      (contDiff_const.smul (direction_smooth t s x u hh hp))).differentiable (by simp) y

  have he : specialDenom ((-(0:ℝ)) • c) y = 1 := by simp [specialDenom,sqLength]
  have hy : y = specialMap ((-(0:ℝ)) • c) y := by simp [specialMap,specialDenom,sqLength]
  have hi := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (inverse_deriv c y) hy
  have hk := (denom_deriv c y).log (show specialDenom ((-(0:ℝ)) • c) y ≠ 0 by rw [he]; exact one_ne_zero)
  have hl : HasDerivAt (fun v => along t s h x (u+v) r y)
      (generator c (along t s h x u r) y) 0 := by
    refine ((hi.add hk).congr_of_eventuallyEq ?_).congr_deriv ?_
    · have hh' : ∀ᶠ v in 𝓝 (0:ℝ), 0 < specialDenom ((-v) • c) y :=
        (denom_deriv c y).continuousAt.eventually_const_lt (by change 0 < specialDenom _ y; rw [he]; exact zero_lt_one)
      exact hh'.mono fun _ hv => carry t u h r x y hs hv
    simp only [generator,he,div_one,map_neg]
    ring
  simpa only [Function.comp_def,add_sub_cancel,mul_one,c] using
    hl.comp_of_eq u ((hasDerivAt_id' u).sub_const u) (sub_self u).symm

end Carry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
