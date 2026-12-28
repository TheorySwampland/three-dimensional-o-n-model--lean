module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Dipole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Normalization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump

/-! A single separated axis value fixes the physical normalization.
At a fixed magnetic law it also identifies every separated kernel and
the magnetic dimension, independently of radial resolution choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open Crossing (Spectrum Resolution)
open Collision.Split (bump bump_at)
open scoped Topology

/-- A radial expansion at a given law, normalized at one separated
pair. There is no covariance assumption on overlapping probes. -/
structure Radial (Q : FieldLaw 2) (Δ : ℝ) (μ : Spectrum) where
  unit : Spacing
  M : MomentFamily 2
  K : Kernel 2
  moments : RepresentsMoments (Q.map (fun ω => unit.val • ω)) M
  separated : RepresentsSeparated M K
  conformal : Conformal K Δ
  axis : K 2 ![0,0] ![0, Pi.single 0 1] = 1
  resolution : Resolution (K 4) Δ μ
  spin : Crossing.Spectrum.SpinBound μ
  lower : 1/2 < Δ
  upper : Δ ≤ 3/4

namespace Radial

variable {Q : FieldLaw 2} {Δ Δ' : ℝ} {μ μ' : Spectrum} {n : ℕ}
    (d : Radial Q Δ μ) (d' : Radial Q Δ' μ')

theorem proportional (l : Fin n → Fin 2) {x : Config 2 n} (hx : Function.Injective x) :
    d'.unit.val ^ n * d.K n l x = d.unit.val ^ n * d'.K n l x := by
  let F (j : ℕ) (i : Fin n) := bump (x i) j
  have ht := FirstZero.Ball.word_limit d.moments d.separated l hx
    (F := F) Rotation.radius_tendsto fun j i => bump_at _ _
  have ht' := FirstZero.Ball.word_limit d'.moments d'.separated l hx
    (F := F) Rotation.radius_tendsto fun j i => bump_at _ _
  refine tendsto_nhds_unique_of_eventuallyEq (ht.const_mul _) (ht'.const_mul _) ?_
  filter_upwards with j
  simp only [FirstZero.Ball.RealWord, mixedMoment_map_smul]
  ring

theorem unit_unique : d.unit.val = d'.unit.val := by
  have he : (0 : Point 2) ≠ Pi.single 0 1 := by
    intro h
    simpa using congrFun h 0
  have hh := d.proportional (n := 2) d' ![0,0] (Matrix.injective_pair_iff_ne.mpr he)
  erw [d.axis, d'.axis, mul_one, mul_one] at hh
  exact (sq_eq_sq₀ d.unit.property.le d'.unit.property.le).mp hh.symm

theorem kernel_eq (l : Fin n → Fin 2) {x : Config 2 n} (hx : Function.Injective x) :
    d.K n l x = d'.K n l x := by
  have he := d.proportional d' l hx
  rw [d.unit_unique d'] at he
  exact mul_left_cancel₀ (pow_pos d'.unit.property n).ne' he

include d d' in
theorem dimension_unique : Δ = Δ' := by
  let y : Point 2 := Pi.single 0 2
  have hy : (0 : Point 2) ≠ y := by
    intro h
    simpa [y] using congrFun h 0
  have hr : radius (0 - y) = 2 := by
    norm_num [radius, y, Pi.single_apply, Fin.sum_univ_succ]
  have hh := d.kernel_eq (n := 2) d' ![0,0] (Matrix.injective_pair_iff_ne.mpr hy)
  erw [Crossing.pair_of_axis d.conformal d.axis hy,
    Crossing.pair_of_axis d'.conformal d'.axis hy, Collision.powerKernel,
    Collision.powerKernel, hr] at hh
  exact mul_left_cancel₀ (by norm_num : (-2 : ℝ) ≠ 0)
    ((Real.strictMono_rpow_of_base_gt_one one_lt_two).injective hh)

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
