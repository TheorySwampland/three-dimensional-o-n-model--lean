module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Gaussian
public import NonzeroQFT.SpectralWedgePlancherel
public import NonzeroQFT.SpectralWedgeGlue

/-! Fourier inversion on the logarithmic diamond, with a bound that
depends only on the original branch bounds and the chosen inner width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter NonzeroQFT NonzeroQFT.SpectralWedge Set Complex
open scoped Topology

variable {p : ℝ → ℝ → ℂ} {C α β : ℝ}

def diamondValue (p : ℝ → ℝ → ℂ) (z : ℂ × ℂ) : ℂ :=
  spectralWedgeIntegral (spectralPlaneFourier (damped p)) z /
    spectralWedgeDamping 0 z.1 z.2

theorem Cross.weighted (h : Cross rightPlane p) (hβ : 0 < β) (hb : β < Real.pi/2) :
    SpectralWedgeL2 (2*Real.pi*β) (spectralPlaneFourier (damped p)) := by
  obtain ⟨α,hβα,hα⟩ := exists_between hb
  obtain ⟨⟨f⟩,⟨g⟩⟩ := h
  exact spectralWedgeL2_of_norm_exp_le hβα
    (continuous_spectralPlaneFourier f.damped_integrable).aestronglyMeasurable
    (fourier_decay f g (le_max_left _ _) (le_max_right _ _) (hβ.trans hβα) hα)

theorem Cross.diamond_diff (h : Cross rightPlane p) :
    DifferentiableOn ℂ (diamondValue p) (logDiamond (Real.pi/2)) := by
  have hd : DifferentiableOn ℂ (spectralWedgeIntegral (spectralPlaneFourier (damped p)))
      (logDiamond (Real.pi/2)) := by
    intro z hz
    change |z.1.im| + |z.2.im| < Real.pi/2 at hz
    obtain ⟨β,hzβ,hβ⟩ := exists_between hz
    have hβ₀ : 0 < β := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans_lt hzβ
    have ht := differentiableOn_spectralWedgeIntegral
      (continuous_spectralPlaneFourier h.first.some.damped_integrable).aestronglyMeasurable
      (h.weighted hβ₀ hβ)
    exact (ht.differentiableAt ((isOpen_logDiamond β).mem_nhds hzβ)).differentiableWithinAt
  unfold diamondValue
  simp only [div_eq_mul_inv]
  exact hd.mul ((differentiable_spectralWedgeDamping 0).differentiableOn.inv
    (fun z _ => spectralWedgeDamping_ne_zero 0 z.1 z.2))

theorem Cross.diamond_real (h : Cross rightPlane p) (x y : ℝ) :
    diamondValue p (x,y) = p (Real.exp x) (Real.exp y) := by
  have hf := h.first.some.damped_integrable
  have hb : 0 < Real.pi/2 := by positivity
  have h₁ := integrable_of_spectralWedgeL2 (by positivity)
    (continuous_spectralPlaneFourier hf).aestronglyMeasurable
    (h.weighted (half_pos hb) (half_lt_self hb))
  have he := spectralWedgeIntegral_fourier_real h.first.some.continuous_damped hf h₁ (x,y)
  unfold diamondValue
  change spectralWedgeIntegral _ ((x:ℂ),(y:ℂ)) / spectralWedgeDamping 0 x y = _
  rw [show spectralWedgeIntegral _ ((x:ℂ),(y:ℂ)) = _ from he]
  change spectralWedgeDamping 0 x y * _ / spectralWedgeDamping 0 x y = _
  field_simp [spectralWedgeDamping_ne_zero]

/-- An L¹ majorant for the inverse integrand independent of the trace. -/
def envelope (C α β : ℝ) (k : ℝ × ℝ) : ℝ :=
  gaussianBound C α * Real.exp (-(2*Real.pi*(α-β)*‖k‖))

theorem envelope_integrable (C : ℝ) (hβα : β < α) : Integrable (envelope C α β) := by
  let F (k : ℝ × ℝ) := (Real.exp (-(2*Real.pi*(α-β)*‖k‖)) : ℂ)
  have hm : AEStronglyMeasurable F volume := (show Continuous F by unfold F; fun_prop
    ).aestronglyMeasurable
  have hb (k : ℝ × ℝ) : ‖F k‖ * Real.exp (2*Real.pi*(α-β)*‖k‖) ≤ 1 := by
    rw [show F k = (Real.exp (-(2*Real.pi*(α-β)*‖k‖)) : ℂ) from rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_add]
    simp
  have ha := sub_pos.mpr hβα
  have h₂ := spectralWedgeL2_of_norm_exp_le (half_lt_self ha) hm hb
  have hi := (integrable_of_spectralWedgeL2 (by positivity) hm h₂).norm.const_mul (gaussianBound C α)
  unfold envelope
  simpa only [F,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hi

theorem integrand_bound (f : Slice rightPlane p) (g : Slice rightPlane (Function.swap p))
    (hf : f.bound ≤ C) (hg : g.bound ≤ C) (ha : 0 < α) (hα : α < Real.pi/2)
    {z : ℂ × ℂ} (hz : z ∈ logDiamond β) (k : ℝ × ℝ) :
    ‖spectralWedgeIntegrand (spectralPlaneFourier (damped p)) z k‖ ≤ envelope C α β k := by
  change |z.1.im| + |z.2.im| < β at hz
  have h := fourier_decay f g hf hg ha hα k
  apply (norm_spectralWedgeIntegrand_le _ hz.le k).trans
  unfold envelope
  apply le_trans _ (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _))
  rw [mul_assoc ‖spectralPlaneFourier (damped p) k‖,← Real.exp_add]
  exact le_of_eq (by congr 2; ring)

theorem center_damping {z w : ℂ} (hz : z.re = 0) (hw : w.re = 0) :
    1 ≤ ‖spectralWedgeDamping 0 z w‖ := by
  rw [spectralWedgeDamping,Complex.norm_exp,Real.one_le_exp_iff]
  simp only [ofReal_zero,neg_zero,zero_mul,zero_sub,neg_re,add_re,pow_two,mul_re,hz,hw]
  nlinarith [sq_nonneg z.im,sq_nonneg w.im]

theorem origin_bound (f : Slice rightPlane p) (g : Slice rightPlane (Function.swap p))
    (hf : f.bound ≤ C) (hg : g.bound ≤ C) (ha : 0 < α) (hα : α < Real.pi/2)
    (hβα : β < α) {z : ℂ × ℂ} (hz : z ∈ logDiamond β)
    (h₁ : z.1.re = 0) (h₂ : z.2.re = 0) :
    ‖diamondValue p z‖ ≤ ∫ k, envelope C α β k := by
  rw [diamondValue,norm_div]
  apply (div_le_self (norm_nonneg _) (center_damping h₁ h₂)).trans
  exact norm_integral_le_of_norm_le (envelope_integrable C hβα)
    (Eventually.of_forall (integrand_bound f g hf hg ha hα hz))

def shiftedProfile (p : ℝ → ℝ → ℂ) (a b x y : ℝ) := p (Real.exp a * x) (Real.exp b * y)

def Slice.rescale (f : Slice rightPlane p) (a b : ℝ) :
    Slice rightPlane (shiftedProfile p a b) where
  value z y := f.value (Real.exp a * z) (Real.exp b * y)
  bound := f.bound
  nonneg := f.nonneg
  continuous := by
    let T (z : ℂ × ℝ) : ℂ × ℝ := (Real.exp a * z.1,Real.exp b * z.2)
    have ht : Continuous T := by unfold T; fun_prop
    apply f.continuous.comp ht.continuousOn
    intro z hz
    refine ⟨?_,mem_univ _⟩
    change 0 < ((Real.exp a : ℂ) * z.1).re
    simpa only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using mul_pos (Real.exp_pos a) (show 0 < z.1.re from hz.1)
  diff y := (f.diff _).comp (differentiable_const _ |>.mul differentiable_id).differentiableOn
    (fun z hz => by
      change 0 < ((Real.exp a : ℂ) * z).re
      simpa only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using mul_pos (Real.exp_pos a) (show 0 < z.re from hz))
  size z hz y := f.size _ (by
    change 0 < ((Real.exp a : ℂ) * z).re
    simpa only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using mul_pos (Real.exp_pos a) (show 0 < z.re from hz)) _
  trace x hx y := by
    rw [← ofReal_mul]
    exact f.trace _ (mul_pos (Real.exp_pos a) (show 0 < x from hx)) _

theorem Cross.rescale (h : Cross rightPlane p) (a b : ℝ) :
    Cross rightPlane (shiftedProfile p a b) :=
  ⟨⟨h.first.some.rescale a b⟩,⟨h.second.some.rescale b a⟩⟩

/-- Re-centering at a real pair changes neither the strip width nor the
two separate bounds. The original and shifted inversions agree by uniqueness. -/
theorem Cross.translate (h : Cross rightPlane p) (a b : ℝ) {z : ℂ × ℂ}
    (hz : z ∈ logDiamond (Real.pi/2)) :
    diamondValue p ((a : ℂ) + z.1,(b : ℂ) + z.2) =
      diamondValue (shiftedProfile p a b) z := by
  let T (w : ℂ × ℂ) : ℂ × ℂ := ((a : ℂ) + w.1,(b : ℂ) + w.2)
  have ht : Differentiable ℂ T := by unfold T; fun_prop
  have hm : MapsTo T (logDiamond (Real.pi/2)) (logDiamond (Real.pi/2)) := by
    intro w hw
    simpa [T,logDiamond] using hw
  apply eqOn_logDiamond_of_real (h.diamond_diff.comp ht.differentiableOn hm)
    (h.rescale a b).diamond_diff _ hz
  intro x y
  simp only [Function.comp_apply,T,← ofReal_add,h.diamond_real,
    (h.rescale a b).diamond_real,shiftedProfile,Real.exp_add]

theorem Cross.inner_bound (h : Cross rightPlane p) (hβ : 0 < β) (hb : β < Real.pi/2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z ∈ logDiamond β, ‖diamondValue p z‖ ≤ D := by
  obtain ⟨α,hβα,hα⟩ := exists_between hb
  let f := h.first.some
  let g := h.second.some
  let C := max f.bound g.bound
  refine ⟨max 0 (∫ k, envelope C α β k),le_max_left _ _,fun z hz => ?_⟩
  let w : ℂ × ℂ := (z.1 - z.1.re,z.2 - z.2.re)
  have hw : w ∈ logDiamond β := by simpa [w,logDiamond] using hz
  have he := h.translate z.1.re z.2.re (z := w) (lt_trans hw hb)
  have hzw : ((z.1.re : ℂ) + w.1,(z.2.re : ℂ) + w.2) = z := by
    simp [w]
  rw [hzw] at he
  rw [he]
  apply le_trans _ (le_max_right _ _)
  exact origin_bound (f.rescale z.1.re z.2.re) (g.rescale z.2.re z.1.re)
    (le_max_left _ _) (le_max_right _ _) (hβ.trans hβα) hα hβα hw
    (by simp [w]) (by simp [w])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
