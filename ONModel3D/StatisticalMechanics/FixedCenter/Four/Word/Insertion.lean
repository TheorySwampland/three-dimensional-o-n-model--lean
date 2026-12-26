module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Field

/-! The exact profile formula for a tilted insertion against a bounded record observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E J : Type} {s L : ℝ} {G : Graph N V E}
  {p : Profile N V E} {X : Finset V} {Y : Finset E} {i : V} {k m : ℕ}
  {q : XY.Charge (Table V E)} {ξ : J → XY.Charge (Table V E)} {b : J → ℝ}

variable [Fintype V] [Fintype E] [Fintype J] (G : Graph N V E)
  (ξ : J → XY.Charge (Table V E)) (b : J → ℝ) (q : XY.Charge (Table V E))

omit [Fintype V] in
theorem angular_field (s : ℝ) (p : Profile N V E) (θ : Table V E → Circle) :
    XY.angleWeight (Sum.elim (graph G) ξ) (Sum.elim (rates G s p) b) 1 θ =
      XY.angleWeight (graph G) (rates G s p) 1 θ * XY.angleWeight ξ b 1 θ := by
  simp only [XY.angleWeight, Fintype.sum_sum_type, Pi.one_apply, Sum.elim_inl, Sum.elim_inr,
    Real.exp_add]

theorem profile_inner (s : ℝ) (p : Profile N V E) (c : ℝ) :
    (∫ θ, View.joint G s p θ * (c * (XY.re (q θ) * XY.angleWeight ξ b 1 θ))
      ∂XY.product (Table V E)) = c * weight G s ξ b q p := by
  rw [weight, XY.coefficient, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp only [View.joint, angular_field]
  ring

variable {f : Profile N V E → ℝ}

theorem profile_marked (hs : 0 < s) (hf : Measurable f) (hb : ∀ p, |f p| ≤ 1) :
    Integrable (fun p => f (View.clear G p) * weight G s ξ b q p) (radial N V E) ∧
    (∫ x, f (View.record G s x) * inserted G s ξ b q x ∂G.snap s) =
      ∫ p, f (View.clear G p) * weight G s ξ b q p ∂radial N V E := by
  let F (p : Profile N V E) (θ : Table V E → Circle) :=
    f p * (XY.re (q θ) * XY.angleWeight ξ b 1 θ)
  have hm : Measurable (Function.uncurry F) :=
    (hf.comp measurable_fst).mul
      (((XY.continuous_re.comp (map_continuous q)).mul
        (XY.continuous_angleWeight ξ b 1)).measurable.comp measurable_snd)
  have hi : Integrable (fun x => F (View.record G s x) (View.phase G s x)) (G.snap s) := by
    refine (integrable_tilt G s ξ b).mono' (hm.comp
      ((View.continuous_record G s).measurable.prodMk
        (View.measurable_phase G s))).aestronglyMeasurable ?_
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs]
    change |f (View.record G s x) * inserted G s ξ b q x| ≤ _
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb _)).trans (inserted_abs G s ξ b q x)
  have hd := profile_integrable G hs hm hi
  have he := (profile_integral G hs hm hi).trans (integral_prod _ hd)
  have hj := hd.integral_prod_left
  simp only [F, profile_inner] at he hj
  exact ⟨hj, he⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
