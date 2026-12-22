module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A positive linear functional can be obtained by rounding the
bounded residence times jointly. The first moment decreases. The
second moment converges for every pair in the two finite windows,
so all the lower bounds survive the same rounding. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open XY (evaluation freeState)
open Bridge Bridge.Arm Dipole
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
  (free_at_chi betaChi_pos)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ}

open NearLeg (Marked MarkedLaw)
open NearLeg.MarkedLaw (read read_mem)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {w : Site → Ω → ℝ} {S E F : Finset Site} {D m : ℕ} {ρ B : ℝ}
  {x y z : Site}

/-- Third and higher moments will be estimated from the separated
readings on this same approximation. -/
def MarkedTime (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Site)
    (E F S : Finset Site) (m D : ℕ) (ρ B : ℝ) : Prop :=
  ∃ (Ω : Type) (W : (Ω → ℝ) →ₗ[ℝ] ℝ) (w : Site → Ω → ℝ),
    Time ν z E F S W w ∧ W 1 ≤ 1 ∧ Marked W w S m D ρ B

theorem rounded_first_le (h : MarkedLaw μ w S m D ρ B) (hx : x ∈ S) (n : ℕ) :
    h.average n (read S n x) ≤ ∫ s, w x s ∂μ := by
  have hi : Integrable (w x) μ := by
    refine (integrable_const (1:ℝ)).mono' (h.measurable x hx).aestronglyMeasurable
      (Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (h.bound x hx s).1]
    exact (h.bound x hx s).2
  rw [h.average_eq]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => (read_mem n hx _).1)
    hi (Eventually.of_forall (h.read_le n hx))

theorem tendsto_rounded_second (h : MarkedLaw μ w S m D ρ B)
    (hx : x ∈ S) (hy : y ∈ S) :
    Tendsto (fun n => h.average n (read S n x * read S n y)) atTop
      (𝓝 (∫ s, w x s * w y s ∂μ)) := by
  simp only [h.average_eq, Pi.mul_apply]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => ?_) (integrable_const _) (fun n => Eventually.of_forall fun s => ?_)
    (Eventually.of_forall fun s => (h.read_tendsto hx s).mul (h.read_tendsto hy s))
  · exact (((measurable_of_countable (read S n x)).comp (h.measurable_round n)).mul
      ((measurable_of_countable (read S n y)).comp (h.measurable_round n))).aestronglyMeasurable
  · have hu := read_mem n hx (h.round n s)
    have hv := read_mem n hy (h.round n s)
    rw [Real.norm_of_nonneg (mul_nonneg hu.1 hv.1)]
    exact (mul_le_mul hu.2 hv.2 hv.1 zero_le_one).trans_eq (one_mul _)

theorem rounded_second_lower (h : MarkedLaw μ w S m D ρ B)
    (hx : x ∈ S) (hy : y ∈ S) {c : ℝ} (hc : c ≤ ∫ s, w x s * w y s ∂μ) :
    ∀ᶠ n in atTop, c / 2 ≤ h.average n (read S n x * read S n y) := by
  rcases le_or_gt c 0 with h₀ | h₀
  · filter_upwards with n
    have hp : 0 ≤ read S n x * read S n y :=
      fun _ => mul_nonneg (read_mem n hx _).1 (read_mem n hy _).1
    exact (div_nonpos_of_nonpos_of_nonneg h₀ zero_le_two).trans
      ((map_zero (h.average n)).symm.le.trans ((h.average_mono n) hp))
  · exact (tendsto_rounded_second h hx hy).eventually (le_mem_nhds ((half_lt_self h₀).trans_le hc))

/-- A finite measure of mass at most one, with bounded time entries,
produces the needed finite-vector functional. -/
theorem markedTime_of_law (h : MarkedLaw μ w S m D ρ B)
    (hm : μ.real Set.univ ≤ 1) (hE : E ⊆ S) (hF : F ⊆ S)
    (h₁ : ∀ x ∈ S, (∫ s, w x s ∂μ) ≤ first ν z x)
    (h₂ : ∀ x ∈ E, ∀ y ∈ F, second ν z x y ≤ ∫ s, w x s * w y s ∂μ) :
    MarkedTime ν z E F S m D ρ B := by
  have ht : ∀ᶠ n in atTop, ∀ x ∈ E, ∀ y ∈ F,
      second ν z x y / 2 ≤ h.average n (read S n x * read S n y) :=
    (eventually_all_finset E).mpr fun x hx => (eventually_all_finset F).mpr fun y hy =>
      rounded_second_lower h (hE hx) (hF hy) (h₂ x hx y hy)
  obtain ⟨n,hn⟩ := ht.exists
  exact ⟨_, h.average n, read S n,
    ⟨h.average_mono n, (h.rounded n).nonneg,
      fun x hx => (rounded_first_le h hx n).trans (h₁ x hx), hn⟩,
    (h.average_one n).le.trans hm, h.rounded n⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower
end
