module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Law

/-! Differentiate the fixed signed law at the original letter
distribution. The source of the linear equation is computed by
applying the first posterior coefficient to the base distribution.
The uniqueness argument uses only a right inverse off constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Reference.Action Reference.Action.Series MvPowerSeries Module

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Type*} [AddCommGroup E] [Module ℝ E]
    {e : E} {q : Dual ℝ E} {Q : Series ι (Dual ℝ E)}
    {F : ι → MvPowerSeries ι ℝ} {A : (ι →₀ ℕ) → Module.End ℝ E}

theorem Law.first (h : Law F A q e Q) (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0) (i : ι) (x : E) :
    term (Finsupp.single i 1) Q x - term (Finsupp.single i 1) Q (A 0 x) =
      q (A (Finsupp.single i 1) x) := by
  have hs : Same 1 Q (embed q) := by
    intro d h₁
    rw [(Finsupp.degree_eq_zero_iff d).mp (show d.degree = 0 by omega),h.initial,Series.initial]
  let d := Finsupp.single i (1:ℕ)
  have hn : d ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  let B := fun k => Dual.transpose (A k)
  have he := higher_gain hz hd B hs d (by rw [Finsupp.degree_single]; decide)
  change term d (propagate F A Q - linear (B 0) Q) =
    term d (lift B (change (step F) (embed q)) - linear (B 0) (embed q)) at he
  rw [h.fixed,map_sub,term_linear,change_embed (step_zero hz),map_sub,term_linear,
    term_embed,ite_eq_right hn,map_zero,sub_zero,lift_embed] at he
  exact DFunLike.congr_fun he x

theorem Law.first_unit (h : Law F A q e Q) (i : ι) :
    term (Finsupp.single i 1) Q e = 0 := by
  have hn : Finsupp.single i (1:ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have he := congrArg (coeff (Finsupp.single i 1)) h.normalized
  rwa [reading,value_embed,coeff_one,ite_eq_right hn] at he

def differential (Q : Series ι (Dual ℝ E)) (u : ι → ℝ) : Dual ℝ E :=
  ∑ i, u i • term (Finsupp.single i 1) Q

omit [DecidableEq ι] in
theorem differential_apply (Q : Series ι (Dual ℝ E)) (u : ι → ℝ) (x : E) :
    differential Q u x = ∑ i, u i * term (Finsupp.single i 1) Q x := by
  simp only [differential,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem Law.identify (h : Law F A q e Q) (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0) (u : ι → ℝ) (D : Dual ℝ E)
    (hr : ∀ x, ∃ y, y - A 0 y = x - q x • e)
    (he : D e = 0)
    (hs : ∀ x, D x - D (A 0 x) = ∑ i, u i * q (A (Finsupp.single i 1) x)) :
    differential Q u = D := by
  have hu : differential Q u e = 0 := by
    simp only [differential_apply,h.first_unit,mul_zero,Finset.sum_const_zero]
  apply LinearMap.ext
  intro x
  obtain ⟨y,hy⟩ := hr x
  have hb : differential Q u (y - A 0 y) = D (y - A 0 y) := by
    rw [map_sub,map_sub,hs,differential_apply,differential_apply,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_sub,h.first hz hd]
  rwa [hy,map_sub,map_smul,hu,smul_zero,sub_zero,map_sub,map_smul,he,smul_zero,sub_zero] at hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end
