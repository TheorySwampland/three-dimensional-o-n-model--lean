module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Definition
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cap.Sphere.Result
import Mathlib.Tactic

/-! Use a narrower cap at every site to lower-bound the partition
function. Its product volume costs at most a linear factor in the
scale per site on the logarithmic scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cap

open Filter MeasureTheory
open LeeYang (prior)
open ExternalField (unit)

variable {N : ℕ+}

def narrow (j : Fin N) (n r : ℕ) : Set (Pattern N (box r)) :=
  Set.univ.pi fun _ => {s : Spin N | ‖s.val - (unit j).val‖ ≤ 1/(n:ℝ)^100}

theorem narrow_measurable (j : Fin N) (n r : ℕ) : MeasurableSet (narrow j n r) :=
  MeasurableSet.univ_pi fun _ => measurableSet_le
    (continuous_subtypeVal.sub continuous_const).norm.measurable measurable_const

theorem exp_neg_le {n : ℕ} (hn : 0 < n) (P : ℕ) :
    Real.exp (-((P:ℝ) * n)) ≤ 1/(n:ℝ)^P := by
  rw [Real.exp_neg, Real.exp_natCast_mul, ← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (Nat.cast_nonneg _)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _)

theorem volume (N : ℕ+) : ∃ D : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (j : Fin N) (r : ℕ),
    Real.exp ((box r).card * (-((D:ℝ)*n))) ≤ (prior ↥(box r) N).real (narrow j n r) := by
  obtain ⟨D,hD⟩ := Sphere.lower N 100
  refine ⟨D,?_⟩
  filter_upwards [hD, eventually_gt_atTop 0] with n hc hn j r
  rw [narrow, prior, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe, ENNReal.toReal_pow, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le ((exp_neg_le hn D).trans (hc j)) _

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cap
end
