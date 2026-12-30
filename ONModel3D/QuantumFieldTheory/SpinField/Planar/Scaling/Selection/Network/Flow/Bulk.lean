module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume.Diameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume.Similarity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The inverse cube of the distance to the labels has a finite integral. It
is bounded by the gap integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Volume MeasureTheory Set Metric
open QFTInfra.Foundation (Point radius)
open scoped ENNReal

variable {ι : Type*} [Fintype ι] [Nonempty ι] {z : ι → Point 2} {s : ι → ℝ}

/-- The distance of a point to the labels, where no label is closer than
its own size. -/
def reach (z : ι → Point 2) (s : ι → ℝ) (y : Space) : ℝ := ⨅ i, max (dist y (center (z i))) (s i)

omit [Fintype ι] [Nonempty ι] in
theorem measurable_reach [Countable ι] : Measurable (reach z s) :=
  Measurable.iInf fun _ => (measurable_id.dist measurable_const).max measurable_const

theorem reach_attained (y : Space) : ∃ i, reach z s y = max (dist y (center (z i))) (s i) := by
  obtain ⟨i,hi⟩ := exists_eq_ciInf_of_finite (f := fun i => max (dist y (center (z i))) (s i))
  exact ⟨i,hi.symm⟩

theorem reach_pos (hs : ∀ i, 0 < s i) (y : Space) : 0 < reach z s y := by
  obtain ⟨i,hi⟩ := reach_attained (z := z) (s := s) y
  rw [hi]
  exact (hs i).trans_le (le_max_right _ _)

theorem reach_lt {y : Space} {u : ℝ} (h : reach z s y < u) : y ∈ balls z s u := by
  obtain ⟨i,hi⟩ := reach_attained (z := z) (s := s) y
  rw [hi] at h
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp h
  exact mem_iUnion.mpr ⟨i,h₂.le,h₁⟩

theorem inverse_cube {r D : ℝ} (hr : 0 < r) (hD : r ≤ D) :
    (r^3)⁻¹ = (D^3)⁻¹ + ∫ u in Ioc r D, 3/u^4 := by
  have hderiv : ∀ u ∈ uIcc r D, HasDerivAt (fun u : ℝ => -(u^3)⁻¹) (3/u^4) u := by
    intro u hu
    rw [uIcc_of_le hD] at hu
    have hu₀ := hr.trans_le hu.1
    have h := ((hasDerivAt_pow 3 u).inv (pow_ne_zero 3 hu₀.ne')).neg
    refine h.congr_deriv ?_
    push_cast
    field_simp
  have hint : IntervalIntegrable (fun u : ℝ => 3/u^4) volume r D := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hD]
    exact continuousOn_const.div (by fun_prop) fun u hu => pow_ne_zero 4 (hr.trans_le hu.1).ne'
  rw [← intervalIntegral.integral_of_le hD,intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- The inverse cube of the distance to the labels is integrated by the
gap integral. -/
theorem bulk_bound (hs : ∀ i, 0 < s i) {D : ℝ} {S : Set Space} (hS : MeasurableSet S)
    (hSD : ∀ y ∈ S, reach z s y < D) :
    ∫⁻ y in S, ENNReal.ofReal ((reach z s y)^3)⁻¹ ≤
      ENNReal.ofReal (3*omega z s D + (D^3)⁻¹ * mass z s D) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨y₀,hy₀⟩
  · simp
  have hD : 0 < D := (reach_pos hs y₀).trans (hSD y₀ hy₀)
  let k (u : ℝ) : ℝ≥0∞ := ENNReal.ofReal (3/u^4)
  have hk : Measurable k := by unfold k; fun_prop
  have hpoint : ∀ y ∈ S, ENNReal.ofReal ((reach z s y)^3)⁻¹ =
      ENNReal.ofReal (D^3)⁻¹ + ∫⁻ u in Ioc 0 D, (Ioi (reach z s y)).indicator k u := by
    intro y hy
    have hr := reach_pos hs y (z := z)
    rw [inverse_cube hr (hSD y hy).le,ENNReal.ofReal_add (by positivity)
      (setIntegral_nonneg measurableSet_Ioc fun u _ => by positivity)]
    congr 1
    have hc : ContinuousOn (fun u : ℝ => 3/u^4) (Icc (reach z s y) D) :=
      continuousOn_const.div (by fun_prop) fun u hu => pow_ne_zero 4 (hr.trans_le hu.1).ne'
    rw [ofReal_integral_eq_lintegral_ofReal
      ((hc.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall fun u => by positivity),lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi]
    congr 2
    ext u
    exact ⟨fun h => ⟨h.1,hr.trans h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  have hmeas : Measurable (fun p : Space × ℝ => (Ioi (reach z s p.1)).indicator k p.2) := by
    have : MeasurableSet {p : Space × ℝ | reach z s p.1 < p.2} :=
      measurableSet_lt (measurable_reach.comp measurable_fst) measurable_snd
    exact (hk.comp measurable_snd).indicator this
  rw [setLIntegral_congr_fun hS hpoint,lintegral_add_left measurable_const,
    lintegral_const,Measure.restrict_apply_univ,
    lintegral_lintegral_swap hmeas.aemeasurable]
  have hinner (u : ℝ) (hu : u ∈ Ioc 0 D) :
      ∫⁻ y in S, (Ioi (reach z s y)).indicator k u ≤ ENNReal.ofReal (3*density z s u) := by
    have he (y : Space) : (Ioi (reach z s y)).indicator k u =
        ({y | reach z s y < u} : Set Space).indicator (fun _ => k u) y := rfl
    simp only [he]
    rw [lintegral_indicator_const (measurableSet_lt measurable_reach measurable_const)]
    calc
      _ ≤ k u * volume (balls z s u) := by
        have hE : {y : Space | reach z s y < u} ⊆ balls z s u := fun y hy => reach_lt hy
        exact mul_le_mul_right ((Measure.restrict_apply_le _ _).trans (measure_mono hE)) (k u)
      _ = ENNReal.ofReal (3*density z s u) := by
        rw [← ofReal_measureReal (mass_finite z s u).ne]
        have : 0 ≤ 3/u^4 := by positivity
        unfold k
        rw [← ENNReal.ofReal_mul this]
        congr 1
        change 3/u^4 * mass z s u = 3*(mass z s u/u^4)
        ring
  have hsecond : ∫⁻ u in Ioc 0 D, ∫⁻ y in S, (Ioi (reach z s y)).indicator k u ≤
      ENNReal.ofReal (3*omega z s D) := by
    refine (setLIntegral_mono' measurableSet_Ioc hinner).trans_eq ?_
    rw [omega,← integral_const_mul,ofReal_integral_eq_lintegral_ofReal
      ((Volume.integrable z s D hs).const_mul 3)
      (Filter.Eventually.of_forall fun u => mul_nonneg zero_le_three (density_nonneg z s u))]
  have hfirst : ENNReal.ofReal (D^3)⁻¹ * volume S ≤ ENNReal.ofReal ((D^3)⁻¹ * mass z s D) := by
    rw [ENNReal.ofReal_mul (by positivity),mass,ofReal_measureReal (mass_finite z s D).ne]
    gcongr
    exact fun y hy => reach_lt (hSD y hy)
  have h₀ : 0 ≤ (D^3)⁻¹ * mass z s D := mul_nonneg (by positivity) measureReal_nonneg
  rw [add_comm (3*omega z s D),ENNReal.ofReal_add h₀
    (mul_nonneg zero_le_three (Volume.nonneg z s D))]
  exact add_le_add hfirst hsecond

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
