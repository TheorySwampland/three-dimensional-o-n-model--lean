module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Compact
import Mathlib.Tactic.Linarith

/-! From the raw pulse table to the interval budget of the limiting arms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

open Critical NonGaussian
open Selection.Speed (spacing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {P : FieldLaw 2} {δ : FieldLaw 2 → ℝ} {t : ℕ → ℝ}
  {G L : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {x y : Ω → ℝ} {R : ℝ}
  {F : ℝ × ℝ → ℝ} {z c C B K H E : ℝ}

open Window (table)

/-- A uniform ceiling at the fixed apertures bounds every finite arm
on every compact interval. In particular no potential, or initial
slope, has to be known in advance. -/
theorem Secant.budget (T : Secant ν S p δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hlat : T.lattice = sample L X) (hx : Measurable x)
    (hxy : ∀ᵐ r ∂ρ, |x r| ≤ R ∧ |y r| ≤ R)
    (ha : Window.Pulse.Average L X G ρ x y)
    (hs : Window.Secant F G z c C) (hceil : Ceiling (table F z)) : T.Budget := by
  intro P hP a b
  obtain ⟨t, ht, hl⟩ := ((probe_trajectory hν hS hp).mem P).mp hP
  let u := min a b
  let v := max a b
  have huv : u ≤ v := min_le_max
  obtain ⟨r, hr⟩ := hxy.exists
  have hR := (abs_nonneg _).trans hr.1
  have hj := (sub_le_self u hR).trans (huv.trans (le_add_of_nonneg_right hR))
  obtain ⟨D, _, hd⟩ := hceil
  let A := 2 * (|T.loss 0| + 1)
  refine ⟨(D + D + ((v + R) - (u - R)) * (Real.pi / 2 * A + C)) / (Real.pi / 2), fun n => ?_⟩
  have hlow := T.average_lower hν hS hp ht hl hlat hx hxy ha (u - R) (v + R)
  obtain ⟨k, hnk, hk, hk'⟩ := ((eventually_ge_atTop n).and (hlow.and hd)).exists
  obtain ⟨i, hi, hi₁, hi₂⟩ := (hk.and
    (((tendsto_atTop_add_const_right atTop (u - R) ht).eventually hk').and
      ((tendsto_atTop_add_const_right atTop (v + R) ht).eventually hk'))).exists
  have hcont := T.continuous_padded hν hS hp hP k
  have hlabel : ∀ᵐ r ∂ρ, |x r| ≤ R := hxy.mono fun _ h => h.1
  have hcomp : (∫ s in uIcc a b, T.field n (Orbit.timeAct p s P)) ≤
      ∫ s in u..v, T.padded P k s := by
    have hf := (T.continuous_field hν hS hp n).comp_continuous
      (Orbit.continuous_timeAct hν hS hp hP) (Orbit.timeAct_mem hν hS hp hP)
    rw [intervalIntegral.integral_of_le huv, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_on (hf.continuousOn.integrableOn_compact isCompact_uIcc)
      (hcont.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
      (fun s _ => (T.order _ (Orbit.timeAct_mem hν hS hp hP s) hnk).trans
        (le_add_of_nonneg_right (abs_nonneg _)))
  refine hcomp.trans ((integral_le_shifted hx hlabel hcont
    (T.padded_nonneg hν hS hp hP k) huv).trans ?_)
  apply (le_div_iff₀' (half_pos Real.pi_pos)).mpr
  apply (integrated hs hj le_rfl (continuous_shifted hx hlabel hcont) hi).trans
  exact add_le_add (sub_le_iff_le_add'.mpr (by
    linarith only [(abs_le.mp hi₁).1, (abs_le.mp hi₂).2])) le_rfl

/-- Simultaneously recover the growing continuum family and its compact
integral budget from the same two pulse words and transport table. -/
theorem ArmLimit.budget {f : ℕ → FieldLaw 2 → ℝ}
    (h : ArmLimit ν S p L X f)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hl : Window.Pulse.Lattice L X B K H E) (hK : 0 ≤ K) (hH : 0 < H) (hE : 0 < E)
    (hx : Measurable x) (hxy : ∀ᵐ r ∂ρ, |x r| ≤ R ∧ |y r| ≤ R)
    (ha : Window.Pulse.Average L X G ρ x y) (hs : Window.Secant F G z c C)
    (hc : 0 < c) (hloc : Local (table F z)) :
    ∃ T : Secant ν S p (deficit f), T.field = f ∧ T.lattice = sample L X ∧ T.Budget := by
  obtain ⟨T, hf, hlat⟩ := h.secant hl hK hH hE
  have hceil := hloc.of_pulse hs hc hl hK hH hE hxy ha
  exact ⟨T, hf, hlat, T.budget hν hS hp hlat hx hxy ha hs hceil⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
