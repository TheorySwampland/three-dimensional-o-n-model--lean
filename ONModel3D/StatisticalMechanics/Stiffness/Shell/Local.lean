module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Site
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Excess
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Arrival
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Reading
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The energy balance at one site for a source bounded by one, with real integrals
over the state. All terms are bounded functions of the environment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Color hiding climb rise excess
open Mark (Axes)
open Directional (adjacent)
open Walk (Walks pot push speed rate inflow inner)
open scoped ENNReal

variable {N : ℕ+} {β R : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {Q : Finset Site} {g : Site → ℝ}

theorem pot_cover (β R : ℝ) (E : Axes N) (Q : Finset Site) (g : Site → ℝ) (x : Site)
    (σ : SpinConfiguration N) : pot β R E Q g x (cover E σ) = pot β R E Q g x σ := by
  rw [pot, pot, amplitude_p_cover]

theorem rate_cover (β : ℝ) (E : Axes N) (x y : Site) (σ : SpinConfiguration N) :
    rate β E x y (cover E σ) = rate β E x y σ := by
  rw [rate, rate, amplitude_p_cover, amplitude_q_cover]

theorem speed_cover (β : ℝ) (E : Axes N) (x : Site) (σ : SpinConfiguration N) :
    speed β E x (cover E σ) = speed β E x σ := by
  rw [speed, speed, amplitude_p_cover, amplitude_q_cover]

theorem inflow_cover (β : ℝ) (E : Axes N) (x : Site) (σ : SpinConfiguration N) :
    inflow β E x (cover E σ) = inflow β E x σ := by
  rw [inflow, inflow, amplitude_p_cover, amplitude_q_cover]

theorem push_cover (β R : ℝ) (E : Axes N) (Q : Finset Site) (g : Site → ℝ) (x : Site)
    (σ : SpinConfiguration N) : push β R E Q g x (cover E σ) = push β R E Q g x σ := by
  rw [push, push, source, source, amplitude_p_cover, amplitude_q_cover]

/-- The source is at most the derivative of the weighted sum of the heights. -/
theorem push_le (β R : ℝ) (E : Axes N) (Q : Finset Site) (g : Site → ℝ) (x : Site)
    (σ : SpinConfiguration N) :
    push β R E Q g x σ ≤ |pull β 0 (amplitude E.p σ) Q g x| / R ^ 2 := by
  refine max_le ?_ (by positivity)
  rw [source]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg R)
  have h1 := Span.amplitude_mem_q E σ x
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) h1.1).trans ?_
  exact mul_le_of_le_one_left (abs_nonneg _) h1.2

/-- The balance at one site. -/
theorem integral_site (h : Walks β E ν) (hβ : 0 < β)
    (hi : ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E) (hR : R ≠ 0) (hg : ∀ x, 0 ≤ g x)
    (hg' : ∀ y ∈ Q, |g y| ≤ 1) (x : Site) :
    ∫ σ, inflow β E x σ * pot β R E Q g x σ ^ 2 ∂ν.toMeasure +
        ∫ σ, spent β R E Q g x σ ∂ν.toMeasure ≤ ∫ σ, paid β R E Q g x σ ∂ν.toMeasure := by
  let K := (∑ y ∈ Q, g y) / R ^ 2
  let M := (1 + (0 + 6 * β) * (Q.card * 7)) / R ^ 2
  have hW := Walk.measurable_pot hβ.le R E Q g
  have hr := Walk.measurable_push hβ.le R E Q g
  have hu0 := Walk.pot_nonneg (Q := Q) hβ.le hg R E
  have hu1 := Walk.pot_le (Q := Q) hβ.le hg R E
  have hs0 := Walk.push_nonneg β R E Q g
  have hs1 (σ : SpinConfiguration N) : push β R E Q g x σ ≤ M :=
    (push_le β R E Q g x σ).trans (div_le_div_of_nonneg_right
      (abs_pull_le_card hβ.le le_rfl (Local.axisP E) hg' x σ) (sq_nonneg R))
  have hK : 0 ≤ K := div_nonneg (Finset.sum_nonneg fun y _ => hg y) (sq_nonneg R)
  have hM : 0 ≤ M := by positivity
  have hsq (y : Site) (σ : SpinConfiguration N) : pot β R E Q g y σ ^ 2 ∈ Set.Icc 0 (K ^ 2) :=
    ⟨sq_nonneg _, pow_le_pow_left₀ (hu0 y σ) (hu1 y σ) 2⟩
  have hin (σ : SpinConfiguration N) : inflow β E x σ ∈ Set.Icc 0 (6 * β) :=
    ⟨Walk.inflow_nonneg hβ.le E x σ, Walk.inflow_le hβ.le E x σ⟩
  have hsp (σ : SpinConfiguration N) : speed β E x σ ∈ Set.Icc 0 1 :=
    ⟨Walk.speed_nonneg hβ.le E x σ, Walk.speed_le_one β E x σ hβ.le⟩
  -- the three functions
  have m1 : Measurable fun σ => inflow β E x σ * pot β R E Q g x σ ^ 2 :=
    (Walk.measurable_inflow hβ.le E x).mul ((hW x).pow_const 2)
  have m2 : Measurable (spent β R E Q g x) := Finset.measurable_fun_sum _ fun y _ =>
    (measurable_rate hβ.le E x y).mul (((hW x).sub (hW y)).pow_const 2)
  have m3 : Measurable (paid β R E Q g x) := (Finset.measurable_fun_sum _ fun y _ =>
    (measurable_rate hβ.le E x y).mul ((hW y).pow_const 2)).add
      ((((Walk.measurable_speed hβ.le E x).mul (hr x)).mul (hW x)).const_mul 2)
  have n1 (σ : SpinConfiguration N) : 0 ≤ inflow β E x σ * pot β R E Q g x σ ^ 2 :=
    mul_nonneg (hin σ).1 (sq_nonneg _)
  have n2 (σ : SpinConfiguration N) : 0 ≤ spent β R E Q g x σ :=
    Finset.sum_nonneg fun y _ => mul_nonneg (rate_mem hβ.le E x y σ).1 (sq_nonneg _)
  have n3 (σ : SpinConfiguration N) : 0 ≤ paid β R E Q g x σ :=
    add_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (rate_mem hβ.le E x y σ).1 (sq_nonneg _))
      (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (hsp σ).1 (hs0 x σ)) (hu0 x σ)))
  have b1 (σ : SpinConfiguration N) : |inflow β E x σ * pot β R E Q g x σ ^ 2| ≤
      6 * β * K ^ 2 := by
    rw [abs_of_nonneg (n1 σ)]
    exact mul_le_mul (hin σ).2 (hsq x σ).2 (sq_nonneg _) (by positivity)
  have b2 (σ : SpinConfiguration N) : |spent β R E Q g x σ| ≤
      (adjacent x).card * (β * K ^ 2) := by
    rw [abs_of_nonneg (n2 σ), ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun y _ => ?_
    refine mul_le_mul (rate_mem hβ.le E x y σ).2 ?_ (sq_nonneg _) hβ.le
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_iff.mpr ⟨?_, ?_⟩) 2
    · linarith [hu0 y σ, hu1 x σ]
    · linarith [hu0 x σ, hu1 y σ]
  have b3 (σ : SpinConfiguration N) : |paid β R E Q g x σ| ≤
      (adjacent x).card * (β * K ^ 2) + 2 * (1 * M * K) := by
    rw [abs_of_nonneg (n3 σ), ← nsmul_eq_mul]
    refine add_le_add (Finset.sum_le_card_nsmul _ _ _ fun y _ =>
      mul_le_mul (rate_mem hβ.le E x y σ).2 (hsq y σ).2 (sq_nonneg _) hβ.le) ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (hsp σ).2 (hs1 σ) (hs0 x σ) zero_le_one)
      (hu1 x σ) (hu0 x σ) (by positivity)) zero_le_two
  have h1 := lintegral_site (Q := Q) h hβ hi hR hg x
  rw [← Walk.ofReal_integral m1 b1 n1, ← Walk.ofReal_integral m2 b2 n2,
    ← Walk.ofReal_integral m3 b3 n3, ← ENNReal.ofReal_add (integral_nonneg n1) (integral_nonneg n2),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg n3), integral_shade E ν m1.aestronglyMeasurable,
    integral_shade E ν m2.aestronglyMeasurable, integral_shade E ν m3.aestronglyMeasurable] at h1
  simpa only [spent, paid, inflow_cover, pot_cover, rate_cover, speed_cover, push_cover] using h1

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
