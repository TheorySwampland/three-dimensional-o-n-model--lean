module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone.Positive

/-! One dominating window controls the two-point form and the deficit form,
summable/average.md, (1), with the value of the deficit on one window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric spinSymmetric_of_isotropic)
open Threshold (BoundaryState)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F f g h k : Site →₀ ℝ}

/-- The window is dominated by `F`. -/
def Below (F f : Site →₀ ℝ) : Prop := ∀ x, |f x| ≤ F x

theorem Below.add_nonneg (h : Below F f) : 0 ≤ F + f := fun x => by
  have := (abs_le.mp (h x)).1
  simp only [Finsupp.coe_zero,Pi.zero_apply,Finsupp.add_apply]
  linarith

theorem Below.neg (h : Below F f) : Below F (-f) := fun x => by
  rw [Finsupp.neg_apply,abs_neg]; exact h x

theorem Below.self (hF : 0 ≤ F) : Below F F := fun x => (abs_of_nonneg (hF x)).le

theorem Below.nonneg (h : Below F f) : 0 ≤ F := fun x => (abs_nonneg _).trans (h x)

theorem form_third (hs : IsSpinSymmetric ν) (f g h h' k : Site →₀ ℝ) :
    form i j ν f g (h+h') k = form i j ν f g h k + form i j ν f g h' k := by
  rw [form_pair hs,form_add,← form_pair hs f g h k,← form_pair hs f g h' k]

theorem form_third_neg (hs : IsSpinSymmetric ν) (f g h k : Site →₀ ℝ) :
    form i j ν f g (-h) k = -form i j ν f g h k := by
  rw [form_pair hs,← neg_one_smul ℝ h,form_smul,← form_pair hs f g h k,neg_one_mul]

theorem form_fourth (hs : IsSpinSymmetric ν) (f g h k k' : Site →₀ ℝ) :
    form i j ν f g h (k+k') = form i j ν f g h k + form i j ν f g h k' := by
  rw [form_swap_right,form_third hs,form_swap_right f g k h,form_swap_right f g k' h]

theorem form_second (hs : IsSpinSymmetric ν) (f g g' h k : Site →₀ ℝ) :
    form i j ν f (g+g') h k = form i j ν f g h k + form i j ν f g' h k := by
  rw [form_swap hs,form_add,form_swap hs g f,form_swap hs g' f]

theorem green_second (f g g' : Site →₀ ℝ) :
    green i ν f (g+g') = green i ν f g + green i ν f g' := by
  rw [green_comm,green_add,green_comm g f,green_comm g' f]

theorem green_neg (f g : Site →₀ ℝ) : green i ν (-f) g = -green i ν f g := by
  rw [← neg_one_smul ℝ f,green_smul,neg_one_mul]

section
variable (hs : BoundaryState β ν) (hij : i ≠ j)
include hs hij

/-- The two-point form is nonnegative on nonnegative windows. -/
theorem green_nonneg (hg : 0 ≤ g) (hh : 0 ≤ h) : 0 ≤ green i ν g h := by
  have hi : IsSpinSymmetric ν := spinSymmetric_of_isotropic hs.isotropic
  have hz (w : Site →₀ ℝ) (hw : 0 ≤ w) (x : Site) : |(0 : Site →₀ ℝ) x| ≤ w x := by
    simpa using hw x
  have hr := line_rayleigh hs hij (hz g hg) (hz h hh) 0 0
  have h0 (w : Site →₀ ℝ) : ∫ σ, (line i j w 0 σ).re ∂ν.toMeasure = 0 :=
    odd_zero hi (Complex.continuous_re.comp (continuous_line i j w 0)) fun σ => by
      rw [line_neg,Complex.neg_re]
  have hf (k : Fin N) (σ : SpinConfiguration N) : field k 0 σ = 0 := by simp [field]
  have he (σ : SpinConfiguration N) : line i j 0 0 σ = 0 := by simp [line,hf]
  have hp (σ : SpinConfiguration N) : (line i j g 0 σ * line i j h 0 σ).re =
      -(field i g σ * field i h σ) := by simp [line,hf]
  simp only [he,Complex.exp_zero,mul_one,h0,hp,integral_neg,Complex.one_re,integral_const,
    probReal_univ,smul_eq_mul,mul_zero] at hr
  exact neg_nonpos.mp hr

theorem green_abs (hf : Below F f) (hg : Below F g) : |green i ν f g| ≤ green i ν F F := by
  have h1 := green_nonneg hs hij hf.add_nonneg hg.add_nonneg
  have h2 := green_nonneg hs hij hf.neg.add_nonneg hg.neg.add_nonneg
  have h3 := green_nonneg hs hij hf.add_nonneg hg.neg.add_nonneg
  have h4 := green_nonneg hs hij hf.neg.add_nonneg hg.add_nonneg
  have hn (u w : Site →₀ ℝ) : green i ν u (-w) = -green i ν u w := by
    rw [green_comm,green_neg,green_comm]
  simp only [green_add,green_second,green_neg,hn] at h1 h2 h3 h4
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem form_abs_same (f : Site →₀ ℝ) (hh : Below F h) (hk : Below F k) :
    |form i j ν f f h k| ≤ form i j ν f f F F := by
  have hi : IsSpinSymmetric ν := spinSymmetric_of_isotropic hs.isotropic
  have h1 := form_nonneg hs hij f hh.add_nonneg hk.add_nonneg
  have h2 := form_nonneg hs hij f hh.neg.add_nonneg hk.neg.add_nonneg
  have h3 := form_nonneg hs hij f hh.add_nonneg hk.neg.add_nonneg
  have h4 := form_nonneg hs hij f hh.neg.add_nonneg hk.add_nonneg
  have hn (u w : Site →₀ ℝ) : form i j ν f f u (-w) = -form i j ν f f u w := by
    rw [form_swap_right,form_third_neg hi,form_swap_right]
  simp only [form_third hi,form_fourth hi,form_third_neg hi,hn] at h1 h2 h3 h4
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem form_diagonal (hf : Below F f) : form i j ν f f F F ≤ form i j ν F F F F := by
  rw [form_pair (spinSymmetric_of_isotropic hs.isotropic)]
  exact (le_abs_self _).trans (form_abs_same hs hij F hf hf)

/-- One dominating window controls the deficit form. -/
theorem form_abs (hf : Below F f) (hg : Below F g) (hh : Below F h) (hk : Below F k) :
    |form i j ν f g h k| ≤ form i j ν F F F F := by
  have hi : IsSpinSymmetric ν := spinSymmetric_of_isotropic hs.isotropic
  have hn (u v w : Site →₀ ℝ) : form i j ν u (-w) v k = -form i j ν u w v k := by
    rw [form_swap hi,← neg_one_smul ℝ w,form_smul,form_swap hi w u,neg_one_mul]
  have hn1 (u w : Site →₀ ℝ) : form i j ν (-w) u F F = -form i j ν w u F F := by
    rw [← neg_one_smul ℝ w,form_smul,neg_one_mul]
  have hn2 (u w : Site →₀ ℝ) : form i j ν u (-w) F F = -form i j ν u w F F := by
    rw [form_swap hi,hn1,form_swap hi w u]
  have hn3 (u v w : Site →₀ ℝ) : form i j ν (-w) u v k = -form i j ν w u v k := by
    rw [← neg_one_smul ℝ w,form_smul,neg_one_mul]
  have h1 := abs_le.mp (form_abs_same hs hij (f+g) hh hk)
  have h2 := abs_le.mp (form_abs_same hs hij (f+(-g)) hh hk)
  have h3 := form_diagonal hs hij hf
  have h4 := form_diagonal hs hij hg
  simp only [form_add,form_second hi,hn,hn1,hn2,hn3,form_swap hi g f] at h1 h2
  exact abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩

theorem cross_abs (hf : Below F f) (hg : Below F g) (hh : Below F h) (hk : Below F k) :
    |cross i j ν f g h k| ≤ 3 * form i j ν F F F F := by
  rw [cross_eq]
  have h1 := abs_le.mp (form_abs hs hij hf hh hg hk)
  have h2 := abs_le.mp (form_abs hs hij hf hk hg hh)
  have h3 := abs_le.mp (form_abs hs hij hf hg hh hk)
  exact abs_le.mpr ⟨by linarith [h1.1,h2.1,h3.2],by linarith [h1.2,h2.2,h3.1]⟩

omit hs in
theorem form_same (hs : IsSpinSymmetric ν) (f : Site →₀ ℝ) : form i j ν f f f f =
    green i ν f f ^ 2 - average ν (leg i f * leg i f * (leg i f * leg i f)) / 3 := by
  rw [form,four_same hs hij,cross_average]
  ring

/-- The deficit of one window. -/
theorem form_fourth_moment (f : Site →₀ ℝ) : form i j ν f f f f =
    green i ν f f ^ 2 - (∫ σ, field i f σ ^ 4 ∂ν.toMeasure) / 3 := by
  rw [form_same hij (spinSymmetric_of_isotropic hs.isotropic),average_apply]
  congr 2
  exact integral_congr_ae (.of_forall fun σ => by
    simp only [ContinuousMap.mul_apply,leg_apply]
    ring)

theorem form_le_square (f : Site →₀ ℝ) : form i j ν f f f f ≤ green i ν f f ^ 2 := by
  rw [form_fourth_moment hs hij]
  have : 0 ≤ ∫ σ, field i f σ ^ 4 ∂ν.toMeasure := integral_nonneg fun σ => by positivity
  linarith

end

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone
end
