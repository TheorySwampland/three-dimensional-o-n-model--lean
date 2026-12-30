module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Tame
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Averages, multiples and moved copies of tame variables are tame. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tame

open Filter MeasureTheory Real

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {κ σ r : ℝ} {X Y : Ω → ℝ}

/-- A weighted mean of tame variables is tame at the same scale. -/
theorem average {s : Finset ι} {w : ι → ℝ} {Z : ι → Ω → ℝ} (hκ : 0 < κ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hs : ∑ i ∈ s, w i = 1) (h : ∀ i ∈ s, Tame P κ σ (Z i)) :
    Tame P κ σ fun ω => ∑ i ∈ s, w i * Z i ω := by
  have hp (ω : Ω) : exp (κ * ((∑ i ∈ s, w i * Z i ω)/σ)^2) ≤
      ∑ i ∈ s, w i * exp (κ * (Z i ω/σ)^2) := by
    have h₁ := (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le hw hs (p := fun i => Z i ω/σ)
      (fun _ _ => Set.mem_univ _)
    have h₂ := convexOn_exp.map_sum_le hw hs (p := fun i => κ * (Z i ω/σ)^2) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at h₁ h₂
    refine (exp_le_exp.mpr ?_).trans h₂
    calc κ * ((∑ i ∈ s, w i * Z i ω)/σ)^2 = κ * (∑ i ∈ s, w i * (Z i ω/σ))^2 := by
          rw [Finset.sum_div]
          simp only [mul_div_assoc]
      _ ≤ κ * ∑ i ∈ s, w i * (Z i ω/σ)^2 := mul_le_mul_of_nonneg_left h₁ hκ.le
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  have hm : AEStronglyMeasurable (fun ω => ∑ i ∈ s, w i * Z i ω) P := by
    have h' := Finset.aestronglyMeasurable_fun_sum s (μ := P) (f := fun i ω => w i * Z i ω)
      fun i hi => (h i hi).measurable.const_mul (w i)
    exact h'
  have hm' : AEStronglyMeasurable (fun ω => exp (κ * ((∑ i ∈ s, w i * Z i ω)/σ)^2)) P :=
    continuous_exp.comp_aestronglyMeasurable (((hm.aemeasurable.div_const σ).pow_const 2).const_mul κ
      |>.aestronglyMeasurable)
  have hi : Integrable (fun ω => ∑ i ∈ s, w i * exp (κ * (Z i ω/σ)^2)) P :=
    integrable_finsetSum s fun i hi => (h i hi).integrable.const_mul _
  have hj := hi.mono' hm' (.of_forall fun ω => (norm_of_nonneg (exp_pos _).le).trans_le (hp ω))
  refine ⟨hm,hj,(integral_mono hj hi hp).trans ?_⟩
  rw [integral_finsetSum s fun i hi => (h i hi).integrable.const_mul _]
  calc ∑ i ∈ s, ∫ ω, w i * exp (κ * (Z i ω/σ)^2) ∂P ≤ ∑ i ∈ s, w i * 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (h i hi).bound (hw i hi)
    _ = 2 := by rw [← Finset.sum_mul, hs, one_mul]

theorem const_mul (h : Tame P κ σ Y) (hr : r ≠ 0) : Tame P κ (r*σ) fun ω => r * Y ω := by
  have he (ω : Ω) : r * Y ω/(r*σ) = Y ω/σ := mul_div_mul_left _ _ hr
  exact ⟨h.measurable.const_mul r,by simpa only [he] using h.integrable,by simpa only [he] using h.bound⟩

theorem congr (h : Tame P κ σ Y) (he : Y =ᵐ[P] X) : Tame P κ σ X := by
  have hh : (fun ω => exp (κ * (Y ω/σ)^2)) =ᵐ[P] fun ω => exp (κ * (X ω/σ)^2) := by
    filter_upwards [he] with ω hω
    rw [hω]
  exact ⟨h.measurable.congr he,h.integrable.congr hh,(integral_congr_ae hh).symm.le.trans h.bound⟩

/-- The sum of two tame variables. -/
theorem add (hκ : 0 < κ) (h : Tame P κ σ X) (h' : Tame P κ σ Y) :
    Tame P κ (2*σ) fun ω => X ω + Y ω := by
  have ha := (average (s := Finset.univ) (w := fun _ : Fin 2 => (1/2:ℝ)) (Z := ![X,Y]) hκ
    (fun _ _ => by norm_num) (by norm_num [Fin.sum_univ_two]) (fun i _ => by
      fin_cases i
      · exact h
      · exact h')).const_mul two_ne_zero
  refine ha.congr (.of_forall fun ω => ?_)
  change 2 * ∑ i : Fin 2, 1/2 * ![X,Y] i ω = _
  rw [Fin.sum_univ_two]
  change 2 * (1/2 * X ω + 1/2 * Y ω) = _
  ring

theorem comp {g : Ω → Ω} (h : Tame P κ σ Y) (hg : MeasurePreserving g P P) :
    Tame P κ σ (Y ∘ g) := by
  refine ⟨h.measurable.comp_measurePreserving hg,hg.integrable_comp_of_integrable h.integrable,?_⟩
  refine Eq.trans_le ?_ h.bound
  have hm : AEStronglyMeasurable (fun ω => exp (κ * (Y ω/σ)^2)) (P.map g) := by
    rw [hg.map_eq]
    exact h.integrable.aestronglyMeasurable
  have hi := integral_map hg.measurable.aemeasurable hm
  rw [hg.map_eq] at hi
  exact hi.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tame
