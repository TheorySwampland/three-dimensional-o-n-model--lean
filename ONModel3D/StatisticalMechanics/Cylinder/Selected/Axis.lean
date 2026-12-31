module

public import ONModel3D.StatisticalMechanics.Cylinder.Selected.Cap
public import ONModel3D.StatisticalMechanics.Cylinder.Selected.Change
import Mathlib.Tactic

/-! A cap below the spontaneous magnetization gives a uniform lower
bound on the field partition function. It controls the longitudinal
lower tail for every nonnegative field. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected

open Filter MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Activation (fieldFactor total continuous_total)
open High (Torus)

variable {N : ℕ+} {β δ : ℝ}

theorem field_lower (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (P : ℕ) (hδ : 0 < δ) :
    ∃ A > (0:ℝ), ∀ᶠ i : Rect P in Rect.large P, ∀ h : ℝ, 0 ≤ h →
      A * Real.exp (h * Fintype.card i.T * (spontaneousMagnetization N β - δ)) ≤
        fieldFactor β i.p (0 : Fin N) h := by
  let m := spontaneousMagnetization N β
  have hm' : m ≤ 1 := (spontaneousMagnetization_mem_Icc N β).2
  let ε := min (δ/2) (m/2)
  have he : 0 < ε := lt_min (half_pos hδ) (half_pos hm)
  have he₁ : ε ≤ δ/2 := min_le_left _ _
  have he₂ : ε ≤ m/2 := min_le_right _ _
  let q := m - ε
  have hq : 0 < q := by unfold q; linarith
  have hq' : q < m := sub_lt_self _ he
  have hz : 0 < 1 - ε := by linarith
  have hqz : m - δ ≤ q * (1 - ε) := by
    unfold q
    nlinarith [mul_le_mul_of_nonneg_left hm' he.le]
  let D := (m^2 - q^2)/2
  have hD : 0 < D := half_pos (sub_pos.mpr (pow_lt_pow_left₀ hq' hq.le (by decide : 2 ≠ 0)))
  obtain ⟨U,hU,hc⟩ := cap N (sub_lt_self 1 he)
  refine ⟨D * U,mul_pos hD hU,?_⟩
  filter_upwards [lower hN hβ P hD] with i hi h hh
  have hd : D ≤ Typical.moment N β i.p 0 - q^2 := by
    change m^2 - D < _ at hi
    unfold D at hi ⊢
    linarith
  have hH : 0 ≤ h * (Fintype.card i.T : ℝ) := by positivity
  rw [mul_assoc]
  refine le_trans ?_ (factor (β := β) (p := i.p) hh hq.le hz.le hU hc)
  exact mul_le_mul hd (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hqz hH)) hU.le)
    (by positivity) (hD.le.trans hd)

theorem longitudinal (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (P : ℕ) (hδ : 0 < δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ L : ℕ+ in atTop,
      ∀ a b d : ℕ+, Size P L a b d → ∀ h : ℝ, 0 ≤ h →
        (Ghost.law N β (High.box a b d) h).real
          {σ | torusMean σ 0 ≤ spontaneousMagnetization N β - δ} ≤
            C * Real.exp (-c * (h * Fintype.card (Torus a b d))) := by
  obtain ⟨A,hA,hl⟩ := field_lower hN hβ hm P (half_pos hδ)
  refine ⟨A⁻¹,δ/2,inv_pos.mpr hA,half_pos hδ,?_⟩
  filter_upwards [eventually_comap.mp hl] with L hL a b d hs h hh
  let i : Rect P := ⟨L,a,b,d,hs⟩
  let H := h * (Fintype.card i.T : ℝ)
  let m := spontaneousMagnetization N β
  let E := {σ : PeriodicConfig N i.T | torusMean σ 0 ≤ m - δ}
  have hE : MeasurableSet E := measurableSet_le
    ((EuclideanSpace.proj (0 : Fin N) : SpinSpace N →L[ℝ] ℝ).continuous.comp
      (continuous_torusMean N i.T)).measurable measurable_const
  have hu (σ) (hσ : σ ∈ E) : h * total 0 σ ≤ H * (m - δ) := by
    rw [Shape.total_eq,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hσ (by positivity)
  have hi := ((continuous_total (0 : Fin N) i.T).const_mul h).rexp.integrable_of_hasCompactSupport
    (μ := (torusLaw N β i.p).toMeasure) (.of_compactSpace _)
  refine (tilted_bound hi hE hu (by positivity) (hL i rfl h hh)).trans ?_
  refine (mul_le_of_le_one_left (by positivity) measureReal_le_one).trans_eq ?_
  change Real.exp (H * (m - δ)) / (A * Real.exp (H * (m - δ/2))) =
    A⁻¹ * Real.exp (-(δ/2) * H)
  rw [mul_comm A,← div_div,← Real.exp_sub,← inv_mul_eq_div]
  congr 2
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected
