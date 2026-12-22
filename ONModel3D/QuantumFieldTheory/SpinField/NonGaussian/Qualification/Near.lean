module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Triangle.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range.Record
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Passage from the finite two-leg estimate of `residence-power.md`
to its one-arm bound. At a positive axial sink the recentered
denominator is larger, so a displacement limit is unnecessary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

open Filter Long.Range MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ}
    {ρ A : ℝ} {i v : ℕ}

/-- The positive axial lattice point of dyadic index i. -/
def site (i : ℕ) : Site := Pi.single 0 (↑(2^i : ℕ) : ℤ)

theorem shifted_sink (i : ℕ) : Tendsto (fun v => site i - site v) atTop cofinite := by
  have hi : Function.Injective (fun v => site i - site v) := by
    intro v w h
    have he := congrFun (sub_right_inj.mp h) 0
    simp only [site, Pi.single_eq_same, Nat.cast_inj] at he
    exact (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective he
  simpa only [Nat.cofinite_eq_atTop] using hi.tendsto_cofinite

theorem axial_le_shifted (hν : IsFreeBoundaryState betaChi ν) (h : i ≤ v) :
    axial ν (2^v) ≤ spinTwoPoint ν (site i - site v) := by
  have hle : 2^i ≤ 2^v := Nat.pow_le_pow_right (by decide) h
  have he : site v - site i = Pi.single 0 ((2^v - 2^i : ℕ) : ℤ) := by
    ext j
    by_cases hj : j = 0
    · simp [site, hj, Nat.cast_sub hle]
    · simp [site, Pi.single_eq_of_ne hj]
  rw [← neg_sub, spinTwoPoint_neg (state_of_free hν).stationary, he]
  exact axial_antitone hν (Nat.sub_le (2^v) (2^i))

theorem weight_pos (hν : IsFreeBoundaryState betaChi ν) (ρ : ℝ) (i : ℕ) :
    0 < dyadicWeight (amplitude ν) ρ i :=
  (amplitude_pos hν _).trans_le (self_le_dyadicWeight ..)

/-- Send the far leg to infinity along ordinary records only. The
cofinite limit holds for the translated sinks, as required by the
definition of one visit. -/
theorem visit_upper (hν : IsFreeBoundaryState betaChi ν) (hP : Bridge.Arm.IsVisit betaChi P)
    (hA : 0 < A)
    (hH : ∀ i v : ℕ, i ≤ v → Bridge.fourPoint ν 0 0 (site i) (site v) ≤
      A * boxDensity ν (2^v) * dyadicWeight (amplitude ν) ρ i) :
    ∃ K : ℝ, 0 < K ∧ ∀ i, P (site i) ≤ K * dyadicWeight (amplitude ν) ρ i := by
  rw [free_unique hν free_at_chi] at hH ⊢
  let μ := XY.freeState betaChi
  obtain ⟨c, hc, hl⟩ := axial_lower free_at_chi
  obtain ⟨j, hj, hr⟩ := exists_seq_forall_of_frequently frequently_five_sixths_record
  have hs := (reflected free_at_chi).1
  refine ⟨A / c, by positivity, fun i => ?_⟩
  refine le_of_tendsto ((hP (site i)).comp ((shifted_sink i).comp hj)) ?_
  filter_upwards [hj.eventually (eventually_ge_atTop 3),
    hj.eventually (eventually_ge_atTop i)] with n hn hi
  have hp := Bridge.Arm.spinTwoPoint_pos betaChi_pos (site i - site (j n))
  have he : c * boxDensity μ (2^(j n)) ≤ spinTwoPoint μ (site i - site (j n)) := by
    rw [boxDensity_dyadic]
    exact (hl _ hn (hr n)).trans (axial_le_shifted free_at_chi hi)
  have hw := weight_pos free_at_chi ρ i
  simp only [Function.comp_apply]
  rw [div_le_iff₀ hp, ← Bridge.Arm.fourPoint_origin_eq_visitMoment hs.stationary hs.cubic]
  refine (hH _ _ hi).trans ?_
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left he (show 0 ≤ A / c * dyadicWeight (amplitude μ) ρ i from
      (mul_pos (div_pos hA hc) hw).le))
  unfold μ
  field_simp

/-- The different-root triangle at two positive axial sites. -/
theorem visit_triangle (hν : IsFreeBoundaryState betaChi ν)
    (hP : Bridge.Arm.IsVisit betaChi P) (i v : ℕ) :
    axial ν (2^i) * P (site v) ≤ axial ν (2^v) * P (site i) +
      Bridge.fourPoint ν 0 0 (site i) (site v) := by
  rw [free_unique hν free_at_chi]
  let μ := XY.freeState betaChi
  have h := (abs_sub_le_iff.mp (hP.triangle (site v) (site i)).1).2
  change axial μ (2^i) * P (site v) / axial μ (2^v) - P (site i) ≤
    Bridge.fourPoint μ 0 0 (site i) (site v) / axial μ (2^v) at h
  have hg := axial_pos free_at_chi (2^v)
  rw [sub_le_iff_le_add, div_le_iff₀ hg, add_mul, div_mul_cancel₀ _ hg.ne'] at h
  rw [add_comm, mul_comm (axial _ (2^v))]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification
end
