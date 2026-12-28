module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Relative.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut
import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Free

/-! The critical power bounds the entire heated two-point profile
in the original probe units. This is used at arbitrarily small
distances, so the exact critical exponent is retained. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin

open Critical Heat Filter NonGaussian StatisticalMechanics
open Critical.Interaction (radius)
open Reheat (profile kernel)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {T : ℕ → ℝ} {t Δ e : ℝ} {P Q : FieldLaw 2}

theorem critical_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t u Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (hd : Bond.Detected Q Δ e) :
    ∃ C > (0:ℝ), ∀ r > (0:ℝ), profile P r ≤ C * r ^ (-2*Δ) := by
  obtain ⟨_,_,⟨d⟩,_⟩ := hd
  have hpos : 0 < d.unit.val := d.unit.property
  refine ⟨2 / d.unit.val^2,by positivity,fun r hr => ?_⟩
  let v (i : ℕ) := ⌊r * (u i:ℝ)⌋₊
  have hv : Tendsto (fun i => (v i:ℝ) / u i) atTop (𝓝 r) :=
    (tendsto_nat_floor_mul_div_atTop hr.le).comp
      (tendsto_natCast_atTop_atTop.comp h.strict.tendsto_atTop)
  have hc := d.axis_limit hν hS hp h.strict h.critical.1 hr hv
  rw [div_mul_eq_mul_div,mul_div_assoc]
  refine le_of_tendsto_of_tendsto (Reheat.tendsto_axial hν hS hp h hT ht hr hv) hc ?_
  filter_upwards [Reheat.eventually_band hT ht h.strict.tendsto_atTop] with i hi
  rw [Bond.b,dite_eq_left (h.pos i),inv_pow,div_inv_eq_mul,mul_comm _ (_^2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [free_unique hν NonGaussian.Threshold.free_at_chi]
  exact PhaseDiagram.Threshold.free_twoPoint_mono (Length.in_band hi).1.le hi.2 _

theorem pairCost (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t u Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (hd : Bond.Detected Q Δ e) (hΔ : 0 ≤ Δ)
    (hz : Tendsto (fun i => rate betaChi T m (u i) t) atTop (𝓝 0)) :
    ∃ C > (0:ℝ), PairCost P Δ C := by
  obtain ⟨C,hC,hb⟩ := critical_bound hν hS hp h hT ht hd
  refine ⟨C,hC,fun x hx a b ha hb' ha' hb'' => ?_⟩
  have hr := Collision.radius_pos hx
  have hl := Collision.norm_le_radius x
  rw [Reheat.kernel_radial hν hS hp h hT ht hz x hx]
  refine (mul_le_mul_of_nonneg_left (hb _ hr)
    (mul_nonneg (Real.rpow_nonneg ha.1.le _) (Real.rpow_nonneg hb'.1.le _))).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (Real.rpow_le_rpow ha.1.le (ha'.trans hl) hΔ)
    (Real.rpow_le_rpow hb'.1.le (hb''.trans hl) hΔ) (Real.rpow_nonneg hb'.1.le _)
      (by positivity)) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hr,← two_mul,mul_left_comm,← Real.rpow_add hr,
    show 2*Δ + -2*Δ = 0 by ring,Real.rpow_zero,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin
