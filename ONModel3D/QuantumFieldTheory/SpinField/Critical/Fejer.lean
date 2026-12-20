module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.AxialProfile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-! The unnormalized Fejér kernel of a finite set. Orthogonality is
computed over the period cube in angular frequencies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Set QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

def frequencyCell : Set (Point 2) :=
  univ.pi fun _ => Icc (-Real.pi) Real.pi

theorem frequencyCell_compact : IsCompact frequencyCell :=
  isCompact_univ_pi fun _ => isCompact_Icc

private theorem integral_mode_zero (m : ℤ) (hm : m ≠ 0) :
    (∫ t : ℝ in Icc (-Real.pi) Real.pi, Complex.exp (↑(t * (m : ℝ)) * Complex.I)) = 0 := by
  let c : ℂ := m * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero
  have he (t : ℝ) : (↑(t * (m : ℝ)) : ℂ) * Complex.I = c * t := by
    unfold c
    push_cast
    ring
  have h : Complex.exp (c * Real.pi) = Complex.exp (c * ↑(-Real.pi)) := by
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨m,?_⟩
    unfold c
    push_cast
    ring
  simp only [he]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (neg_le_self Real.pi_pos.le),integral_exp_mul_complex hc,h,sub_self,zero_div]

theorem integral_planeWave_zero (z : Site) (hz : z ≠ 0) :
    (∫ p in frequencyCell, planeWave p (latticePoint 1 z)) = 0 := by
  let g (i : Fin 3) (t : ℝ) := Complex.exp (↑(t * (z i : ℝ)) * Complex.I)
  have h (p : Point 2) : planeWave p (latticePoint 1 z) = ∏ i, g i (p i) := by
    simp only [planeWave,latticePoint,one_mul,Complex.ofReal_sum,Finset.sum_mul,
      Complex.exp_sum,g]
  have hex : ∃ i, z i ≠ 0 := by
    by_contra! he
    exact hz (funext he)
  obtain ⟨i,hi⟩ := hex
  simp only [h]
  rw [frequencyCell,volume_pi,Measure.restrict_pi_pi,integral_fintype_prod_eq_prod g]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (integral_mode_zero (z i) hi)

theorem integral_wave_re (x y : Site) :
    (∫ p in frequencyCell, (planeWave p (latticePoint 1 (y-x))).re) =
      if y = x then volume.real frequencyCell else 0 := by
  by_cases h : y = x
  · subst y
    simp [planeWave,latticePoint]
  · rw [ite_eq_right h]
    have hi := (continuous_planeWave_left (latticePoint 1 (y-x))).continuousOn.integrableOn_compact
      (μ := volume) frequencyCell_compact
    have he := Complex.reCLM.integral_comp_comm hi
    rw [integral_planeWave_zero _ (sub_ne_zero.mpr h),map_zero] at he
    exact he

theorem integral_frequencyPolynomial_sq (S : Finset Site) :
    (∫ p in frequencyCell, ‖frequencyPolynomial S (fun _ => 1) p‖^2) =
      (S.card : ℝ) * volume.real frequencyCell := by
  have hi (x y : Site) :
      IntegrableOn (fun p => (planeWave p (latticePoint 1 (y-x))).re) frequencyCell :=
    (Complex.continuous_re.comp (continuous_planeWave_left _)).continuousOn.integrableOn_compact
      frequencyCell_compact
  simp only [norm_frequencyPolynomial_sq,one_mul]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  have hh (x : Site) (hx : x ∈ S) :
      (∫ p in frequencyCell, ∑ y ∈ S, (planeWave p (latticePoint 1 (y-x))).re) =
        volume.real frequencyCell := by
    rw [integral_finsetSum _ (fun y _ => hi x y)]
    simp [integral_wave_re,hx]
  rw [Finset.sum_congr rfl hh,Finset.sum_const,nsmul_eq_mul]

theorem norm_frequencyPolynomial_le (S : Finset Site) (p : Point 2) :
    ‖frequencyPolynomial S (fun _ => 1) p‖ ≤ S.card := by
  rw [frequencyPolynomial]
  refine (norm_sum_le _ _).trans_eq ?_
  simp [norm_planeWave]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
