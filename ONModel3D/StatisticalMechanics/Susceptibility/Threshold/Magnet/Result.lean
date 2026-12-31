module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnet.Rate
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnet.Moment
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Mirror
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Comparison
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd.Initial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Resample

/-! The single magnetic leg at a transverse mirror. The wall resampling
leaves the reflected pair unchanged. Only the norm at the inner radius
is compared to a finite free box. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnet

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal
open Planar.Stress.Fixed.Shell (mirror)
open NonGaussian (betaChi)
open Synchronous (Reading)
open Direction (Law Signed moment weight_nonneg MirrorPower)
open Determinant (predict)
open scoped ENNReal

variable {β C : ℝ} {ν : Law} {r n : ℕ} {X : Reading} {b : Bool} {d : Fin 3}

theorem Rate.mirror_le (a : Rate β ν C) (hν : Detect.Row β ν)
    (hr : 1 ≤ r) (hn : r < n) (hs : Signed b d X) (hx : DependsOn X (box r : Set Site)) :
    mirror ν X n ≤ C * Direction.weight ν false r n * moment ν 2 X := by
  have hi := Critical.Cut.box_subset (by omega : r ≤ n-1)
  let Y := predict β (box (n-1)) X
  rw [← Detect.mirror_resample hν (by omega : n-1 < n) (.of_continuous X.continuous)
    (hx.mono (Finset.coe_subset.mpr hi))]
  have he := Detect.Displacement.Odd.mirror_second hν (.of_continuous Y.continuous) n
  rw [← Reverse.moment_pow ν Y (by decide : 0 < 2),Nat.cast_ofNat,
    Real.sqrt_sq (show 0 ≤ moment ν 2 Y from ENNReal.toReal_nonneg)] at he
  exact he.trans ((moment_le hν.pos.le hν.gibbs hi hs hx (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
    (mul_le_mul_of_nonneg_right (a r n hr hn) ENNReal.toReal_nonneg))

theorem Rate.mirror_power (a : Rate β ν C) (hC : 0 < C) (hν : Detect.Row β ν) :
    MirrorPower β ν false := by
  obtain ⟨k,M,hM,hm⟩ := Moment.compare
  refine ⟨C*M,mul_pos hC hM,?_⟩
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop 1] with r hk hr X hs hx n hn
  have hsub := Critical.Cut.box_subset (show r ≤ 2*r by omega)
  have hi := (hm hν).local_infinite 0 (show k ≤ 2*r by omega) (by decide : 1 ≤ 6)
    (hx.mono (Finset.coe_subset.mpr hsub))
  rw [Line.moveBy_zero,← hν.state] at hi
  refine (a.mirror_le hν hr (by omega : r < n) hs hx).trans ?_
  refine (mul_le_mul_of_nonneg_left ((Reverse.moment_mono ν X
    (show (2:ℝ≥0∞) ≤ ((6:ℕ):ℝ≥0∞) by norm_num)).trans hi)
    (mul_nonneg hC.le (weight_nonneg ..))).trans_eq ?_
  norm_num
  ring

theorem mirror_power (hν : IsFreeBoundaryState betaChi ν) : MirrorPower betaChi ν false := by
  obtain ⟨C,hC,a⟩ := rate hν
  exact a.mirror_power hC ⟨⟨half_le_self NonGaussian.Threshold.betaChi_pos.le,le_rfl⟩,
    free_unique hν NonGaussian.Threshold.free_at_chi⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnet
