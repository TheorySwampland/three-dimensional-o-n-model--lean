module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Mass
public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Pole
public import ONModel3D.StatisticalMechanics.Stiffness.Vanish.Result

/-! The Newton coefficient controls a shrinking temporal test uniformly in transverse momentum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stiffness.Spectrum

variable {m n : ℕ} {a b : ℕ →₀ ℝ}

variable {M : ℕ} {c : ℝ}

open PhaseDiagram
open FixedCenter.Large (prismMap)
variable {ν : ProbabilityMeasure (SpinConfiguration N)}

open Stiffness (HasSymbol HasSpinAmplitude IsPhase IsScaleRegular spinKernel zone momentumSq)
open Stiffness.Ward (Reads)

variable {K : Site → ℝ} {F : Stiffness.Momentum → ℂ}

theorem jump_sq (t : ℝ) : jump t ≤ t^2 := by
  have h := jump_double (t/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  have hi := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := t/2)) 2
  rw [sq_abs,sq_abs] at hi
  linarith only [h,hi]

theorem away_bound (hF : IsScaleRegular 1 F) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ∈ zone, k ≠ 0 → (∃ i, r ≤ |k i|) → (F k).re ≤ C := by
  obtain ⟨B,hB⟩ := hF.bound
  refine ⟨|B|/r^2,by positivity,fun k hk hn hi => ?_⟩
  obtain ⟨i,hi⟩ := hi
  have he : r^2 ≤ momentumSq k :=
    (pow_le_pow_left₀ hr.le hi 2).trans (by rw [sq_abs]; exact Stiffness.Spin.sq_le_momentumSq k i)
  refine (Complex.re_le_norm _).trans ((le_div_iff₀ (by positivity)).mpr ?_)
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans ?_
  have h := hB k hk hn
  rw [pow_one] at h
  exact h.trans (le_abs_self B)

theorem pole_bound (hA : 0 ≤ A) (hF : IsScaleRegular 1 F)
    (hp : Tendsto (fun k => momentumSq k * F k) (𝓝[≠] 0) (𝓝 (A : ℂ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (k : Stiffness.Momentum), k ∈ zone →
      wave (test m) (k 0) * (F k).re ≤ slow m (k 0) * (A+ε) + 8/m*C := by
  obtain ⟨r,hr,h⟩ := Stiffness.Continuity.pole_upper hp hε
  obtain ⟨C,hC,hc⟩ := away_bound hF hr
  refine ⟨C,hC, fun m k hk => ?_⟩
  have hu := mul_nonneg (slow_nonneg m (k 0)) (add_nonneg hA hε.le)
  have hv : 0 ≤ 8/(m : ℝ)*C := by positivity
  rcases le_total (F k).re 0 with hneg|hpos
  · exact (mul_nonpos_of_nonneg_of_nonpos (wave_test_nonneg _ _) hneg).trans (add_nonneg hu hv)
  by_cases hn : k = 0
  · subst k
    refine le_trans ?_ (add_nonneg hu hv)
    simp [wave_test,jump]
  by_cases hi : ∀ i, |k i| < r
  · refine le_trans ?_ (le_add_of_nonneg_right hv)
    rw [test_factor, mul_comm (jump _),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (slow_nonneg _ _)
    exact (mul_le_mul_of_nonneg_right
      ((jump_sq _).trans (Stiffness.Spin.sq_le_momentumSq k 0)) hpos).trans (h k hn hi)
  · push Not at hi
    exact (mul_le_mul (wave_test_le m _) (hc k hk hn hi) hpos (by positivity)).trans
      (le_add_of_nonneg_left hu)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
