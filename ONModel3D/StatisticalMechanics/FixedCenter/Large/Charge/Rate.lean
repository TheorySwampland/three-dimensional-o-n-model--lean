module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Torus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The pressure per time step of a periodic prism converges to the logarithm
of the layer norm, with uniform bounds in the section and the angle,
continuity/density-energy.md, lines 41–60 and 90–105. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open MeasureTheory LeeYang PhaseDiagram Filter
open scoped Topology

variable {N : ℕ+} {β : ℝ}

/-- The norm of the transfer of a periodic section with one turned plane. -/
def sectionLevel (β : ℝ) {i j : Fin N} (hij : i ≠ j) (M : ℕ) [NeZero M] (t : ℝ) : ℝ :=
  level β (fun _ : ZMod M × ZMod M => (plane hij).turn) (fun _ => t) (sectionPotential N β M)

theorem uniform_eq_lateral {n M : ℕ} (t : ℝ) :
    (fun e : (ZMod n × ZMod M × ZMod M) × Fin 3 => t * uniform e) = lateralTable fun _ => t := by
  funext e
  unfold uniform lateralTable
  split_ifs <;> simp

theorem tendsto_prismGain (hβ : 0 ≤ β) {i j : Fin N} (hij : i ≠ j) (M : ℕ) [NeZero M] (t : ℝ) :
    Tendsto (fun n : ℕ => prismGain β i j (n+1) M t) atTop
      (𝓝 (2 * (Real.log (sectionLevel β hij M t) - Real.log (sectionLevel β hij M 0)) /
        (t^2 * M^2))) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 := tendsto_log_cycle hβ (fun _ : ZMod M × ZMod M => (plane hij).turn) (fun _ => t)
    (sectionPotential N β M)
  have h0 := tendsto_log_cycle hβ (fun _ : ZMod M × ZMod M => (plane hij).turn) 0
    (sectionPotential N β M)
  have h := ((h1.sub h0).const_mul 2).div_const (t^2 * (M:ℝ)^2)
  refine h.congr fun m => ?_
  have hm : (m:ℝ) + 2 ≠ 0 := by positivity
  change _ = 2 * torusGain β (prismMap (m+2) M) i j (fun e => t * uniform e) /
    (t^2 * (((m+2 : ℕ) : ℝ) * M^2))
  rw [uniform_eq_lateral, torusGain_prism hβ hij M m]
  push_cast
  rw [← sub_div, mul_div_assoc', div_div]
  congr 1
  ring

theorem rate_eq (hβ : 0 ≤ β) {i j : Fin N} (hij : i ≠ j) (M : ℕ) [NeZero M] (t : ℝ) :
    rate β i j M t = 2 * (Real.log (sectionLevel β hij M t) - Real.log (sectionLevel β hij M 0)) /
      (t^2 * M^2) := (tendsto_prismGain hβ hij M t).limsup_eq

/-- The norm of a section is read from its rate. -/
theorem log_sectionLevel (hβ : 0 ≤ β) {i j : Fin N} (hij : i ≠ j) (M : ℕ) [NeZero M] {t : ℝ}
    (ht : t ≠ 0) : Real.log (sectionLevel β hij M t) = Real.log (sectionLevel β hij M 0) +
      t^2 / 2 * M^2 * rate β i j M t := by
  rw [rate_eq hβ hij]
  have hM : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  field_simp
  ring

theorem hasRate (hβ : 0 ≤ β) {i j : Fin N} (hij : i ≠ j) : HasRate β i j := by
  intro M _ t _ _
  rw [rate_eq hβ hij]
  exact tendsto_prismGain hβ hij M t

theorem cosh_sub_one_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.cosh t - 1 ≤ t^2 := by
  have h2 : t^2 / 2 ≤ 1 := by nlinarith only [h0, h1]
  have h3 : 0 ≤ t^2 / 2 := by positivity
  have h := (Real.cosh_le_exp_half_sq t)
  have h4 := Real.abs_exp_sub_one_le (x := t^2/2) (by rwa [abs_of_nonneg h3])
  rw [abs_of_nonneg h3] at h4
  linarith only [h, h4, le_abs_self (Real.exp (t^2/2) - 1)]

theorem rateBounded (hβ : 0 ≤ β) {i j : Fin N} (hij : i ≠ j) : RateBounded β i j (2 * β) := by
  intro M _ t h0 h1
  have hM : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hz : 0 < sectionLevel β hij M 0 := level_pos hβ _ _ _
  have hp : 0 < sectionLevel β hij M t := level_pos hβ _ _ _
  have hl : sectionLevel β hij M 0 ≤ sectionLevel β hij M t := level_zero_le hβ _ _ _
  have hu : sectionLevel β hij M t ≤ Real.exp (β * ∑ _x : ZMod M × ZMod M, (Real.cosh t - 1)) *
      sectionLevel β hij M 0 := level_le_exp hβ _ _ _
  rw [rate_eq hβ hij]
  constructor
  · exact div_nonneg (mul_nonneg two_pos.le (sub_nonneg.mpr (Real.log_le_log hz hl))) (by positivity)
  · have h2 := Real.log_le_log hp hu
    rw [Real.log_mul (Real.exp_pos _).ne' hz.ne', Real.log_exp, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, ZMod.card, nsmul_eq_mul] at h2
    push_cast at h2
    rw [div_le_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left (cosh_sub_one_le h0.le h1)
      (mul_nonneg hβ (mul_self_nonneg (M:ℝ)))
    nlinarith only [h2, h3]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
