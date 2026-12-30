module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The magnetic unit controls the arm at every fixed fraction with one common constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage)
open Dose.Leg (Geometry Magnetic)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ e h d γ : ℝ}

open Length.Weak (level level_sq)
open Infrared.Endpoint (arm_level)

variable (m : Scale S Q Δ) (r : Bond.Radial Q Δ μ) (hd : RadialData r e)

theorem fraction {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i => (⌊t * m.u i⌋₊:ℝ) / m.u i) atTop (𝓝 t) :=
  (tendsto_nat_floor_mul_div_atTop ht.le).comp (tendsto_natCast_atTop_atTop.comp m.late)

theorem fraction_mass {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i => (⌊t * m.u i⌋₊:ℝ) * Thermal.m (m.β i)) atTop (𝓝 0) := by
  have hh := (m.fraction ht).mul m.mass
  rw [mul_zero] at hh
  refine hh.congr fun i => ?_
  have hu : 0 < (m.u i:ℝ) := Nat.cast_pos.mpr (m.pos _)
  field_simp

theorem fraction_top {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i => ⌊t * m.u i⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop.comp m.late).const_mul_atTop ht)

include hd

theorem fraction_unit {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    Tendsto (fun i => (t^Δ * m.unit r i)^2 *
      Critical.Drop.axial (m.law i) ⌊q*t*m.u i⌋₊) atTop (𝓝 (2*q^(-2*Δ))) := by
  have hp := mul_pos hq ht
  have hv := (m.unit_axis r hd hp (m.fraction hp)).const_mul ((t^Δ)^2)
  have he : (t^Δ)^2 * (2 * (q*t)^(-2*Δ)) = 2 * q^(-2*Δ) := by
    rw [Real.mul_rpow hq.le ht.le,← Real.rpow_mul_natCast ht.le,
      show Δ * ((2:ℕ):ℝ) = 2*Δ by push_cast; ring,neg_mul,Real.rpow_neg ht.le]
    have hu : 0 < t^(2*Δ) := Real.rpow_pos_of_pos ht _
    field_simp
  rw [he] at hv
  refine hv.congr fun i => ?_
  rw [mul_pow,← mul_assoc ((t^Δ)^2)]

/-- Uniformity is needed in the fraction t, while the starting lattice index can depend on t. -/
theorem level_bound {q : ℝ} (hq : 0 < q) :
    ∃ A > (0:ℝ), ∀ t > (0:ℝ), ∀ᶠ i in atTop,
      (t^Δ * m.unit r i) * Length.Weak.level (m.β i) ⌊q*t*m.u i⌋₊ ≤ A := by
  obtain ⟨η,hη,c,hc,_,_,hg⟩ := Length.Remote.growth Current.bounded_twist
  obtain ⟨n,d,_,hd',hden⟩ := hg.density hη hc
  let L := 2*q^(-2*Δ) + 1
  have hL : 0 < L := by unfold L; positivity
  refine ⟨Real.sqrt (L / d),by positivity,fun t ht => ?_⟩
  filter_upwards [(m.fraction_top (mul_pos hq ht)).eventually_ge_atTop n,
    (m.fraction_mass (mul_pos hq ht)).eventually_le_const zero_lt_one,
    (m.fraction_unit r hd hq ht).eventually_le_const (lt_add_one _)] with i hi hm hu
  let s := ⌊q*t*m.u i⌋₊
  have ha : d * Length.Weak.level (m.β i) s ^2 ≤ Critical.Drop.axial (m.law i) s := by
    rw [level_sq (Length.in_band (m.rows i).band)]
    exact hden _ (m.rows i).band s hi hm
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [mul_pow,Real.sq_sqrt (by positivity),le_div_iff₀ hd']
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left ha
    (sq_nonneg (t^Δ * m.unit r i))).trans hu)

theorem uniform_arm {q : ℝ} (hq : 0 < q) :
    ∃ A > (0:ℝ), ∀ t > (0:ℝ), ∀ᶠ i in atTop,
      (t^Δ * m.unit r i) * Dose.arm (m.β i) (box (⌊q*t*m.u i⌋₊-1)) 0 ≤ A := by
  obtain ⟨A,hA,ha⟩ := m.level_bound r hd hq
  obtain ⟨H,hH,hb⟩ := arm_level Current.bounded_twist
  have hH' := zero_lt_one.trans_le hH
  refine ⟨H*A,by positivity,fun t ht => ?_⟩
  filter_upwards [ha t ht,(m.fraction_top (mul_pos hq ht)).eventually_ge_atTop 2] with i hi hs
  have hu := m.unit_pos r i
  refine (mul_le_mul_of_nonneg_left (hb _ (Length.in_band (m.rows i).band) _ hs)
    (by positivity : 0 ≤ t^Δ * m.unit r i)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi hH'.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale
