module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Local
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Mean
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Reading
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Rate
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Source
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Input
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The source of the potential equation far from the given source. Its product with
the potential is smaller than every power of the distance,
continuity/scalar-variance/potential.md (5) in the energy of a shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Color hiding climb rise excess
open Mark (Axes)
open Frozen (stretched)
open Walk (pot push speed)
open Stiffness.Compact (Source bulk Moments Moderate)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace ENNReal

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- A stretched exponential of the distance is smaller than the inverse fourth power. -/
theorem exists_profile {c : ℝ} (hc : 0 < c) : ∃ B : ℝ, 0 ≤ B ∧ ∀ l : ℕ, 1 ≤ l →
    Local.profile c ((l:ℝ) / 8) ≤ B * ((l:ℝ)⁻¹) ^ 4 := by
  let a := c * (1/8 : ℝ) ^ (1/4 : ℝ)
  have ha : 0 < a := by positivity
  obtain ⟨K, hK, h⟩ := exists_far ha
  refine ⟨K.toReal, ENNReal.toReal_nonneg, fun l hl => ?_⟩
  let z : Site := Pi.single 0 (l:ℤ)
  have hz : ‖z‖ = l := by
    rw [Pi.norm_single, Int.norm_natCast]
  have h1 := h l z hl hz.ge
  have h2 : Local.profile c ((l:ℝ) / 8) = stretched a z := by
    rw [Local.profile, stretched, hz, div_eq_mul_one_div, Real.mul_rpow (Nat.cast_nonneg l)
      (by norm_num)]
    congr 2
    ring
  rw [h2]
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (h1.trans (le_of_eq ?_))
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK,
    ENNReal.ofReal_pow (by positivity), ← inv_eq hl]

/-- The source of the potential at a distance from the given source. -/
theorem exists_source (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) (hm : Moments β E ν)
    (L₀ : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L₀ R Q g → (∀ x, 0 ≤ g x) →
      ∀ l : ℕ, 1 ≤ l → ∀ x, (∀ y ∈ Q, (l:ℝ) / 8 ≤ dist x y) →
        ∫ σ, speed β E x σ * push β R E Q g x σ * pot β R E Q g x σ ∂ν.toMeasure ≤
          C * ((l:ℝ)⁻¹) ^ 4 := by
  obtain ⟨e, hs, -, -⟩ := Cut.selected hβ hν ha
  obtain ⟨c, hc, hd⟩ := Local.exists_decays N hβ ha.positive 0
  have hd := hd ν e 0 0 E hs le_rfl le_rfl ha.equal.le (zero_mul _) (zero_mul _)
  obtain ⟨K, c', hK, hc', hp⟩ := pull_moment hd hβ.le le_rfl 1
  obtain ⟨m, hm'⟩ := exists_moderate hm L₀
  obtain ⟨B, hB, hb⟩ := exists_profile (c := c' / 2) (half_pos hc')
  refine ⟨√K * B * √(m 2), by positivity, fun R hR Q g hg h0 l hl x hx => ?_⟩
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  let u (σ : SpinConfiguration N) : ℝ := pot β R E Q g x σ
  let p (σ : SpinConfiguration N) : ℝ := pull β 0 (amplitude E.p σ) Q g x
  have hu : Moderate ν.toMeasure m u := hm' R hR Q g hg x
  have hpi (q : ℕ) : Integrable (fun σ => |p σ| ^ q) ν.toMeasure :=
    integrable_pull_pow hβ.le le_rfl (Local.axisP E) (fun y _ => hg.bound y) x q
  have hpq : Measurable p := measurable_pull hβ.le 0 (Local.axisP E) Q g x
  have hpm : MemLp p 2 ν.toMeasure := (memLp_two_iff_integrable_sq hpq.aestronglyMeasurable).mpr
    (by simpa only [sq_abs] using hpi 2)
  have h1 : ∫ σ, p σ ^ 2 ∂ν.toMeasure ≤ K * Local.profile c' ((l:ℝ) / 8) := by
    have h2 := hp Q g x ((l:ℝ) / 8) (fun y _ => hg.bound y) (by positivity) hx
    simpa only [Nat.reduceAdd, sq_abs] using h2
  have h2 : √(K * Local.profile c' ((l:ℝ) / 8)) ≤ √K * (B * ((l:ℝ)⁻¹) ^ 4) := by
    rw [Real.sqrt_mul hK]
    refine mul_le_mul_of_nonneg_left ((le_of_eq ?_).trans (hb l hl)) (Real.sqrt_nonneg _)
    rw [Real.sqrt_eq_iff_mul_self_eq (Local.profile_pos _ _).le (Local.profile_pos _ _).le]
    simp only [Local.profile]
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 (σ : SpinConfiguration N) : speed β E x σ * push β R E Q g x σ * u σ ≤ |p σ * u σ| := by
    have hs0 := Walk.push_nonneg β R E Q g x σ
    have hu0 : 0 ≤ u σ := Walk.pot_nonneg hβ.le h0 R E x σ
    have h4 : push β R E Q g x σ ≤ |p σ| := (push_le β R E Q g x σ).trans
      (div_le_self (abs_nonneg _) (one_le_pow₀ hR1))
    rw [abs_mul, abs_of_nonneg hu0]
    refine mul_le_mul_of_nonneg_right ?_ hu0
    exact (mul_le_of_le_one_left hs0 (Walk.speed_le_one β E x σ hβ.le)).trans h4
  have h0' (σ : SpinConfiguration N) : 0 ≤ speed β E x σ * push β R E Q g x σ * u σ :=
    mul_nonneg (mul_nonneg (Walk.speed_nonneg hβ.le E x σ) (Walk.push_nonneg β R E Q g x σ))
      (Walk.pot_nonneg hβ.le h0 R E x σ)
  refine (integral_mono_of_nonneg (.of_forall h0') (hpm.integrable_mul hu.memLp_two).abs
    (.of_forall h3)).trans ((Compact.integral_mul_le hpm hu.memLp_two).trans ?_)
  calc _ ≤ √(K * Local.profile c' ((l:ℝ) / 8)) * √(m 2) :=
        mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt hu.integral_sq) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ ≤ √K * (B * ((l:ℝ)⁻¹) ^ 4) * √(m 2) := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
