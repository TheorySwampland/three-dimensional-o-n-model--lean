module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Band
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample

/-! Test functions of bounded support on the lattice of mesh 1 / R, and the limit of
their Riemann sums along the integers.  -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open Filter MeasureTheory
open Cut (natScale)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QuantumFieldTheory.SpinField.OrderedPhase (samplePoint Scale tendsto_sample_tsum)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

variable {M R : ℕ} {f : RealTest}

theorem natScale_val (hR : 1 ≤ R) : (natScale R).val = R := max_eq_left (by exact_mod_cast hR)

theorem sample_eq (hR : 1 ≤ R) (f : RealTest) (x : Site) :
    sample R f x = f (samplePoint (natScale R) x) := by
  unfold sample samplePoint
  rw [natScale_val hR]

theorem tendsto_natScale : Tendsto natScale atTop atTop :=
  tendsto_Ioi_atTop.mpr (tendsto_atTop_mono (fun _ => le_max_left _ _) tendsto_natCast_atTop_atTop)

theorem sample_zero (hf : Within M f) (hR : 1 ≤ R) {x : Site} (hx : x ∉ box (M * R)) :
    sample R f x = 0 := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  rw [Pressure.box_mem_iff] at hx
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  refine hf _ ⟨i, ?_⟩
  rw [abs_div, abs_of_pos hR0, lt_div_iff₀ hR0]
  have h : ((M * R : ℕ) : ℤ) < |x i| := by
    by_contra hn
    have := abs_le.mp (not_lt.mp hn)
    have := hi this.1
    omega
  exact_mod_cast h

theorem exists_sample_le (f : RealTest) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (R : ℕ) (x : Site), |sample R f x| ≤ B := by
  obtain ⟨B, hB⟩ := f.decay 0 0
  refine ⟨max B 0, le_max_right _ _, fun R x => (le_max_left _ _).trans' ?_⟩
  have h := hB.2 fun i => (x i : ℝ) / R
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
  exact h

/-- The Riemann sums of a test function converge to its integral. -/
theorem tendsto_average_one (hf : Within M f) :
    Tendsto (fun R : ℕ => average M R f fun _ => 1) atTop (𝓝 (∫ y, f y)) := by
  refine (tendsto_sample_tsum tendsto_natScale f).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  rw [tsum_eq_sum (s := box (M * R)) fun x hx => by
    rw [← sample_eq hR, sample_zero hf hR hx, mul_zero], average, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← sample_eq hR, natScale_val hR, mul_one, inv_pow, inv_mul_eq_div]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end
