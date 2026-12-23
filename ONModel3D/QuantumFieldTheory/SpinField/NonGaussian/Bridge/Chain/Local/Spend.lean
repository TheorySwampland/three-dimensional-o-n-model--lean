module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Fade
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror.Cross

/-! Paths with two or three marks in given windows are bounded by products of the times which one path spends in these windows. The windows may overlap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter
open Site (weigh walk spot arm nu Below spent run_below run_measurable nu_leg nu_arm nu_sum nu_mono capped_mix capped_arm
  spot_nonneg run_perm measurable_spent spent_dose cross_start arms_start arm_lag)
open Marks (dose ensemble dose_cont dose_nonneg)
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] {g : Graph I E} {a b χ φ ψ : I → ℝ}

theorem cross_nu (x : I) (ha : 0 ≤ a) (hψ : 0 ≤ ψ) (hb : 0 ≤ b) :
    (∃ e : ℝ≥0∞, e ≠ ∞ ∧ Below g (act (mix g (spot x) a) (act (arm g (spot x) ψ b) (Z g))) e) ∧
      nu g (act (mix g (spot x) a) (act (arm g (spot x) ψ b) (Z g))) =
        weigh a fun c => weigh ψ fun y => weigh b fun c' => walk g [(x,c),(x,y),(y,c')] := by
  have h := run_below g
  have hm := run_measurable g
  obtain ⟨e,he,hE⟩ := capped_arm g (ψ := ψ) (spot_nonneg x) hb
  have hd := (capped_mix (spot_nonneg x) ha).act (hE.act (h []))
  refine ⟨⟨_,ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.one_ne_top he) ENNReal.ofReal_ne_top,hd⟩,?_⟩
  rw [show Z g = Site.run g [] from rfl,nu_leg ha (ENNReal.mul_ne_top ENNReal.one_ne_top he) (hE.act (h []))]
  refine congrArg (weigh a) (funext fun c => ?_)
  rw [act_comm _ _ (hm [])]
  refine (nu_arm hψ hb ENNReal.one_ne_top (h [(x,c)]) (hm [(x,c)]) x).trans ?_
  exact congrArg (weigh ψ) (funext fun y => congrArg (weigh b) (funext fun c' =>
    congrArg (nu g) (run_perm g (l := [(x,y),(y,c'),(x,c)]) (List.perm_append_comm (l₁ := [(x,y),(y,c')]) (l₂ := [(x,c)])))))

theorem arms_nu (x : I) (hφ : 0 ≤ φ) (ha : 0 ≤ a) (hψ : 0 ≤ ψ) (hb : 0 ≤ b) :
    (∃ e : ℝ≥0∞, e ≠ ∞ ∧ Below g (act (arm g (spot x) φ a) (act (arm g (spot x) ψ b) (Z g))) e) ∧
      nu g (act (arm g (spot x) φ a) (act (arm g (spot x) ψ b) (Z g))) =
        weigh φ fun y => weigh a fun c => weigh ψ fun y' => weigh b fun c' => walk g [(x,y),(y,c),(x,y'),(y',c')] := by
  have h := run_below g
  have hm := run_measurable g
  obtain ⟨e,he,hE⟩ := capped_arm g (ψ := ψ) (spot_nonneg x) hb
  obtain ⟨e',he',hE'⟩ := capped_arm g (ψ := φ) (spot_nonneg x) ha
  refine ⟨⟨_,ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.one_ne_top he) he',hE'.act (hE.act (h []))⟩,?_⟩
  rw [show Z g = Site.run g [] from rfl,nu_arm hφ ha (ENNReal.mul_ne_top ENNReal.one_ne_top he) (hE.act (h []))
    (measurable_act _ (hm []))]
  refine congrArg (weigh φ) (funext fun y => congrArg (weigh a) (funext fun c => ?_))
  rw [act_comm _ _ (hm []),act_comm (bare g x y) _ (measurable_act _ (hm []))]
  refine (nu_arm hψ hb ENNReal.one_ne_top (h [(x,y),(y,c)]) (hm [(x,y),(y,c)]) x).trans ?_
  exact congrArg (weigh ψ) (funext fun y' => congrArg (weigh b) (funext fun c' =>
    congrArg (nu g) (run_perm g (l := [(x,y'),(y',c'),(x,y),(y,c)])
      (List.perm_append_comm (l₁ := [(x,y'),(y',c')]) (l₂ := [(x,y),(y,c)])))))

/-- A sum over sites is bounded by a mean over one path. -/
theorem weigh_ensemble (hχ : 0 ≤ χ) (ha : 0 ≤ a) {f : I → Reading I} (hf : ∀ x, ∃ e : ℝ≥0∞, e ≠ ∞ ∧ Below g (f x) e)
    {F : (I → ℝ) → ℝ} (hF : Continuous F) (h₀ : ∀ r, 0 ≤ r → r ≤ 1 → 0 ≤ F r) {G : Reading I}
    (hG : ∀ r, 0 ≤ r → r ≤ 1 → G r ≤ Z g r*ENNReal.ofReal (F r))
    (h : ∑ x, ENNReal.ofReal (χ x)*f x 1 ≤ act (mix g a a) G 1) :
    weigh χ (fun x => nu g (f x)) ≤ ∫ r, F r ∂ensemble g a 1 := by
  choose e he hb using hf
  have h₁ := nu_sum (g := g) (f := f) (d := ∑ x, e x) hχ (fun x => (hb x).weaken
    (Finset.single_le_sum (f := e) (fun _ _ => zero_le) (Finset.mem_univ x)))
      (ENNReal.sum_ne_top.mpr fun x _ => he x) (H := fun q => ∑ x, ENNReal.ofReal (χ x)*f x q) rfl
  rw [← h₁]
  have h₂ := Mirror.crossE_self g ha hF h₀
  have h₃ : (∑ x, ENNReal.ofReal (χ x)*f x 1)/Z g 1 ≤ ENNReal.ofReal (∫ r, F r ∂ensemble g a 1) := by
    rw [← h₂]
    exact ENNReal.div_le_div_right (h.trans (Marks.below _ zero_le_one hG)) _
  have h₄ : 0 ≤ ∫ r, F r ∂ensemble g a 1 := integral_nonneg_of_ae ((Marks.ensemble_bound g a 1).mono fun r hr => h₀ r hr.1 hr.2)
  exact ENNReal.toReal_le_of_le_ofReal h₄ h₃

omit [DecidableEq I] in
theorem spent_real (hψ : 0 ≤ ψ) {r : I → ℝ} (hr : r ≤ 1) : spent ψ 1 r = ENNReal.ofReal (dose ψ 1 r) := by
  simpa only [pow_one] using spent_dose hψ hr 1

/-- Two marks cost at most the product of two times. -/
theorem cross_spend (hχ : 0 ≤ χ) (ha : 0 ≤ a) (hψ : 0 ≤ ψ) :
    (weigh χ fun x => weigh a fun c => weigh ψ fun y => weigh a fun c' => walk g [(x,c),(x,y),(y,c')]) ≤
      ∫ r, dose χ 1 r*dose ψ 1 r ∂ensemble g a 1 := by
  simp only [← fun x => (cross_nu (g := g) x ha hψ ha).2]
  have hm : Measurable (Z g) := measurable_Z g
  refine weigh_ensemble hχ ha (fun x => (cross_nu x ha hψ ha).1) ((dose_cont _ _).mul (dose_cont _ _))
    (fun r _ hr => mul_nonneg (dose_nonneg hχ hr) (dose_nonneg hψ hr))
      (G := fun r => spent ψ 1 r*(spent χ 1 r*Z g r)) (fun r _ hr => ?_) ?_
  · rw [spent_real hψ hr,spent_real hχ hr,ENNReal.ofReal_mul (dose_nonneg hχ hr)]
    exact le_of_eq (by ring)
  · refine (cross_start g χ a ψ a hm zero_le_one).trans_eq ?_
    exact arm_lag _ _ _ _ ((measurable_spent ..).mul hm) 1

/-- Three marks cost at most the product of three times. -/
theorem arms_spend (hχ : 0 ≤ χ) (hφ : 0 ≤ φ) (ha : 0 ≤ a) (hψ : 0 ≤ ψ) :
    (weigh χ fun x => weigh φ fun y => weigh a fun c => weigh ψ fun y' => weigh a fun c' =>
      walk g [(x,y),(y,c),(x,y'),(y',c')]) ≤ ∫ r, dose χ 1 r*(dose φ 1 r*dose ψ 1 r) ∂ensemble g a 1 := by
  simp only [← fun x => (arms_nu (g := g) x hφ ha hψ ha).2]
  have hm : Measurable (Z g) := measurable_Z g
  refine weigh_ensemble hχ ha (fun x => (arms_nu x hφ ha hψ ha).1) ((dose_cont _ _).mul ((dose_cont _ _).mul (dose_cont _ _)))
    (fun r _ hr => mul_nonneg (dose_nonneg hχ hr) (mul_nonneg (dose_nonneg hφ hr) (dose_nonneg hψ hr)))
      (G := fun r => spent ψ 1 r*(spent φ 1 r*(spent χ 1 r*Z g r))) (fun r _ hr => ?_) ?_
  · rw [spent_real hψ hr,spent_real hχ hr,spent_real hφ hr,ENNReal.ofReal_mul (dose_nonneg hχ hr),
      ENNReal.ofReal_mul (dose_nonneg hφ hr)]
    exact le_of_eq (by ring)
  · refine (arms_start g χ φ a ψ a hm zero_le_one).trans_eq ?_
    exact arm_lag _ _ _ _ ((measurable_spent ..).mul ((measurable_spent ..).mul hm)) 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
