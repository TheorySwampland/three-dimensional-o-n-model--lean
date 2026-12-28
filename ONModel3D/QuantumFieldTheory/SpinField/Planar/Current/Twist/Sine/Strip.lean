module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Strip.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Strip.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Strip.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Sine.Reading

/-! Choose the charge-two cutoff using the exponential row for the
ordinary transverse kernel. Its radius can grow inversely with the work. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Strip

open Filter MeasureTheory NonGaussian Threshold StatisticalMechanics
open Current.Field (work magnet magnet_pos work_pos)
open Row (factor volume cost cost_pos rate rate_pos)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

open Current.Field (sine sine_bounds sine_sum sine_reading)

theorem truncate_sine {h μ : ℝ} (hh : 0 < h) (hμ : 0 ≤ μ)
    (hs : Summable (weighted h μ)) {R : ℕ} (hR : 64 ≤ μ * R) :
    (∑' x, sine h x) ≤ 2 * ∑ x ∈ box R, sine h x := by
  have hw (x : Site) : 0 ≤ weighted h μ x :=
    mul_nonneg (Susceptibility.Kernel.nonneg (by decide) (by decide)
      betaChi_pos hh x) (Real.exp_pos _).le
  refine truncate (sine_reading hh) (sine_sum hh).1 hμ (M := 4 * ∑' x, weighted h μ x) ?_ hR
  intro x
  have hx : weighted h μ x ≤ ∑' y, weighted h μ y := by
    simpa using hs.sum_le_tsum {x} (fun y _ => hw y)
  refine (mul_le_mul_of_nonneg_right (sine_bounds hh x).2 (Real.exp_pos _).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (by norm_num)

/-- The cutoff depends on the field but not on the auxiliary period. -/
theorem select (hν : IsFreeBoundaryState betaChi ν) (hs : Row.SingleRoot ν) :
    ∃ a D : ℝ, 0 < a ∧ 1 ≤ D ∧ ∀ t : ℕ, 1 ≤ t → ∀ h : ℝ, 0 < h →
      magnet h ≤ a * Real.sqrt (boxDensity ν t) → work t h ≤ 1 →
      ∃ R : ℕ, t ≤ R ∧ work t h * (R / (t:ℝ)) ≤ D ∧
      (∑' x, sine h x) ≤ 2 * ∑ x ∈ box R, sine h x := by
  obtain ⟨L,a,ha,hu⟩ := uniform hν hs
  obtain ⟨D,hD,hd⟩ := scale L
  refine ⟨a,D,ha,hD,fun t ht h hh hm hw => ?_⟩
  have hq := work_pos ht hh
  obtain ⟨R,hr,hc,hb⟩ := hd t ht _ hq hw
  refine ⟨R,hr,hc,truncate_sine hh ?_ (hu t ht h hh hm hw) hb⟩
  exact div_nonneg (rate_pos _ (by positivity)).le (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Strip
