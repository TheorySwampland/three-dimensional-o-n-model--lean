module

public import ONModel3D.StatisticalMechanics.Cylinder.Cone.Law
public import ONModel3D.StatisticalMechanics.Cylinder.Cone.Coefficient
import Mathlib.Tactic

/-! A uniform disk for a linear reading. The bound depends on the
largest site coefficient and on the volume, with no regularity required
of the profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cone

open MeasureTheory ProbabilityTheory Metric
open Shape (centeredValue)
open QuantumFieldTheory.SpinField.Critical.Activation (fieldLaw)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {β h C : ℝ}
    {g : Fin N → T → ℝ}

def radius (N : ℕ+) (h C : ℝ) := h / (4 * N.val * C)

theorem radius_pos (N : ℕ+) (hh : 0 < h) (hC : 0 < C) : 0 < radius N h C := by
  have := N.pos
  unfold radius
  positivity

theorem on_disk (hβ : 0 ≤ β) (p : Site →+ T) (hh : 0 < h) (hC : 0 < C)
    (hg : ∀ i x, |g i x| ≤ C) {b : ℝ} (hb : |b| ≤ N.val * (Fintype.card T:ℝ) * C) :
    Disk (complexMGF (fun σ => linear g σ - b) (fieldLaw β p (0 : Fin N) h).toMeasure)
      (radius N h C) ((Fintype.card T:ℝ) * h) := by
  have hv : 0 < (Fintype.card T:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn := N.pos
  have hl (z : ℂ) (hz : z ∈ ball 0 (radius N h C)) : N.val * (‖z‖ * C) < h/2 := by
    have ht := (lt_div_iff₀ (by positivity : (0:ℝ) < 4*N.val*C)).mp
      (mem_ball_zero_iff.mp hz)
    linarith only [ht, hh]
  refine geometry (radius_pos N hh hC) (mul_pos hv hh)
    ((continuous_linear g).sub continuous_const)
    (fun z hz => shifted_nonzero p hβ hC.le hg b (hl z hz)) ?_
  intro z hz σ
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul (Complex.abs_re_le_norm _) ((abs_sub _ _).trans
    (add_le_add (linear_le hg σ) hb)) (abs_nonneg _) (norm_nonneg _)).trans ?_
  linarith only [mul_lt_mul_of_pos_left (hl z hz) hv]

theorem centered_disk (hβ : 0 ≤ β) (p : Site →+ T) (hh : 0 < h) (hC : 0 < C)
    (hg : ∀ i x, |g i x| ≤ C) :
    let μ := (fieldLaw β p (0 : Fin N) h).toMeasure
    Disk (complexMGF (centeredValue μ (linear g)) μ)
      (radius N h C) ((Fintype.card T:ℝ) * h) := by
  intro μ
  refine on_disk hβ p hh hC hg (b := ∫ σ, linear g σ ∂μ) ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := N.val * (Fintype.card T:ℝ) * C)
    (ae_of_all _ fun σ => ?_)).trans_eq (by simp)
  rw [Real.norm_eq_abs]
  exact linear_le hg σ

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] {X : Ω → ℝ}

theorem centered_zero (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Continuous X) :
    (∫ ω, centeredValue μ X ω ∂μ) = 0 := by
  unfold centeredValue
  rw [integral_sub (hX.integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_const _)]
  simp

def diagonal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) :=
  (∫ ω, centeredValue μ X ω ^ 4 ∂μ) - 3 * (∫ ω, centeredValue μ X ω ^ 2 ∂μ)^2

theorem diagonal_bound (hβ : 0 ≤ β) (p : Site →+ T) (hh : 0 < h) (hC : 0 < C)
    (hg : ∀ i x, |g i x| ≤ C) :
    |diagonal (fieldLaw β p (0 : Fin N) h).toMeasure (linear g)| ≤
      (48 * (8*N.val*C)^4) * Fintype.card T / h^3 := by
  obtain ⟨L, hL⟩ := (centered_disk hβ p hh hC hg).branch
  have he := hL.cauchy 4
  rw [hL.fourth ((continuous_linear g).sub continuous_const)
    (centered_zero _ (continuous_linear g)), Complex.norm_real, Real.norm_eq_abs] at he
  refine he.trans_eq ?_
  have hn := N.pos
  norm_num [Nat.factorial, radius]
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cone
end
