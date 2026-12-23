module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Form
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Add

/-! The masses of the limit readings as integrals. All readings are nonnegative, and the masses of one mark depend continuously on the base site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open scoped Topology ENNReal
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t r δ : ℝ}
  {a b ψ : Point 2 → ℝ} {x y z X : Point 2}

/-- A mark window has a common distance from the base site and from the boundary. -/
theorem Mark.around (h : Mark t x ψ) (hx : ‖x‖ < t) : ∃ r δ : ℝ, r < t ∧ 0 < δ ∧ ‖x‖ < r ∧
    ∀ X, ‖X-x‖ ≤ δ → Around r δ X ψ := by
  obtain ⟨r,hr,h₁⟩ := h.inside
  obtain ⟨η,hη,h₂⟩ := h.away
  refine ⟨max r ((‖x‖+t)/2),η/2,max_lt hr (by linarith only [hx]),half_pos hη,
    lt_max_of_lt_right (by linarith only [hx]),fun X hX => ⟨h.continuous,h.nonneg,fun y hy =>
      (h₁ y hy).trans (le_max_left ..),fun y hy => ?_⟩⟩
  have h₃ := h₂ y hy
  have h₄ := norm_sub_le_norm_sub_add_norm_sub y X x
  rw [dist_eq_norm]
  linarith only [h₃,h₄,hX]

theorem Around.ne (h : Around r δ X ψ) (hδ : 0 < δ) (hy : ψ y ≠ 0) : y ≠ X := fun he => by
  have := h.away y hy
  rw [he,dist_self] at this
  linarith only [this,hδ]

variable (W : World ν η U v)
include W

theorem w_nonneg (hb : Leg t b) (x y : Point 2) : 0 ≤ (limitField ν U v t).w b x y := by
  dsimp only [limitField]
  refine indicator_nonneg ?_ _
  exact fun p hp => div_nonneg ((good_arm W hb).nonneg W.joint (fun _ => hb.nonneg)
    (spots_two hp.1 hp.2.1 hp.2.2)) zero_le_two

theorem n_nonneg (ha : Leg t a) (hb : Leg t b) (x y : Point 2) : 0 ≤ (limitField ν U v t).n a b x y := by
  dsimp only [limitField]
  refine indicator_nonneg ?_ _
  exact fun p hp => div_nonneg (cross_nonneg W ha hb hp.1 hp.2.1 hp.2.2) (by norm_num)

theorem s_nonneg (ha : Leg t a) (hb : Leg t b) (x y z : Point 2) : 0 ≤ (limitField ν U v t).s a b x y z := by
  dsimp only [limitField]
  refine indicator_nonneg ?_ _
  exact fun p hp => div_nonneg (both_nonneg W ha hb hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
    hp.2.2.2.2.2) (by norm_num)

theorem field_w_measurable (hb : Leg t b) : Measurable fun p : Point 2 × Point 2 => (limitField ν U v t).w b p.1 p.2 := by
  dsimp only [limitField]
  exact open_measurable two_open ((continuous_arm W hb).div_const 2)

theorem field_n_measurable (ha : Leg t a) (hb : Leg t b) :
    Measurable fun p : Point 2 × Point 2 => (limitField ν U v t).n a b p.1 p.2 := by
  dsimp only [limitField]
  exact open_measurable two_open ((continuous_cross W ha hb).div_const 4)

theorem field_s_measurable (ha : Leg t a) (hb : Leg t b) :
    Measurable fun p : Point 2 × Point 2 × Point 2 => (limitField ν U v t).s a b p.1 p.2.1 p.2.2 := by
  dsimp only [limitField]
  exact open_measurable three_open ((continuous_both W ha hb).div_const 16)

/-- The arm of a mark as an integral, and its limit when the base site moves. -/
theorem arm_mass (hb : Leg t b) (hψ : Around r δ x ψ) (hr : r < t) (hδ : 0 < δ) (hx : ‖x‖ < t) :
    mass ψ ((limitField ν U v t).w b x) =
        ENNReal.ofReal ((∫ y, ψ y*gaze ν U v (fun _ : Unit => b) armLabels ![x,y])/2) ∧
      ∀ X : ℕ → Point 2, Tendsto X atTop (𝓝 x) → Tendsto (fun k => ∫ y, ψ y*gaze ν U v (fun _ : Unit => b) armLabels ![X k,y])
        atTop (𝓝 (∫ y, ψ y*gaze ν U v (fun _ : Unit => b) armLabels ![x,y])) := by
  have h (X : ℕ → Point 2) (hX : Tendsto X atTop (𝓝 x)) :=
    window_limit (F := fun x y => gaze ν U v (fun _ : Unit => b) armLabels ![x,y]) (continuous_arm W hb) hψ hr hδ hx hX
  refine ⟨?_,fun X hX => (h X hX).2⟩
  have hi := (h (fun _ => x) tendsto_const_nhds).1
  have e : (fun y => ψ y*(limitField ν U v t).w b x y) = fun y => ψ y*gaze ν U v (fun _ : Unit => b) armLabels ![x,y]/2 := by
    funext y
    by_cases hy : ψ y = 0
    · rw [hy,zero_mul,zero_mul,zero_div]
    · rw [field_w hx ((hψ.inside y hy).trans_lt hr) (hψ.ne hδ hy).symm,mul_div_assoc]
  rw [mass_integral hψ.nonneg (fun y _ => w_nonneg W hb x y) (by rw [e]; exact hi.div_const 2),e,integral_div]

/-- The crossed mark as an integral, and its limit when the base site moves. -/
theorem cross_mass (ha : Leg t a) (hb : Leg t b) (hψ : Around r δ x ψ) (hr : r < t) (hδ : 0 < δ) (hx : ‖x‖ < t) :
    mass ψ ((limitField ν U v t).n a b x) = ENNReal.ofReal ((∫ y, ψ y*crossValue ν U v a b x y)/4) ∧
      ∀ X : ℕ → Point 2, Tendsto X atTop (𝓝 x) → Tendsto (fun k => ∫ y, ψ y*crossValue ν U v a b (X k) y)
        atTop (𝓝 (∫ y, ψ y*crossValue ν U v a b x y)) := by
  have h (X : ℕ → Point 2) (hX : Tendsto X atTop (𝓝 x)) :=
    window_limit (F := fun x y => crossValue ν U v a b x y) (continuous_cross W ha hb) hψ hr hδ hx hX
  refine ⟨?_,fun X hX => (h X hX).2⟩
  have hi := (h (fun _ => x) tendsto_const_nhds).1
  have e : (fun y => ψ y*(limitField ν U v t).n a b x y) = fun y => ψ y*crossValue ν U v a b x y/4 := by
    funext y
    by_cases hy : ψ y = 0
    · rw [hy,zero_mul,zero_mul,zero_div]
    · rw [field_n hx ((hψ.inside y hy).trans_lt hr) (hψ.ne hδ hy).symm,mul_div_assoc]
  rw [mass_integral hψ.nonneg (fun y _ => n_nonneg W ha hb x y) (by rw [e]; exact hi.div_const 4),e,integral_div]

/-- The mass of two arms as an integral. -/
theorem both_mass (hb : Leg t b) (hψ : Around r δ X ψ) (hr : r < t) (hδ : 0 < δ) (hX : ‖X‖ < t) :
    double ψ ψ ((limitField ν U v t).s b b X) = ENNReal.ofReal (bothMass ν U v ψ b X/16) := by
  obtain ⟨h₁,h₂,h₃⟩ := bothMass_eq W hψ hb hδ hr
  have e (y : Point 2) (hy : ψ y ≠ 0) : ∀ᵐ z, ψ z*(limitField ν U v t).s b b X y z = ψ z*bothValue ν U v b b X y z/16 := by
    have hn : ∀ᵐ z : Point 2, z ≠ y := compl_mem_ae_iff.mpr (measure_singleton y)
    filter_upwards [hn] with z hz
    by_cases h : ψ z = 0
    · rw [h,zero_mul,zero_mul,zero_div]
    · rw [field_s hX ((hψ.inside y hy).trans_lt hr) ((hψ.inside z h).trans_lt hr) (hψ.ne hδ hy).symm
        (hψ.ne hδ h).symm hz.symm,mul_div_assoc]
  have g : ∀ᵐ y, ENNReal.ofReal (ψ y)*mass ψ ((limitField ν U v t).s b b X y) =
      ENNReal.ofReal (ψ y*∫ z, ψ z*(limitField ν U v t).s b b X y z) := by
    filter_upwards [h₁] with y hy
    by_cases h : ψ y = 0
    · rw [h,zero_mul,ENNReal.ofReal_zero,zero_mul]
    rw [mass_integral hψ.nonneg (fun z _ => s_nonneg W hb hb X y z) (((hy h).div_const 16).congr ((e y h).mono fun z hz => hz.symm)),
      ENNReal.ofReal_mul (hψ.nonneg y)]
  have k : (fun y => ψ y*∫ z, ψ z*(limitField ν U v t).s b b X y z) =
      fun y => (ψ y*∫ z, ψ z*bothValue ν U v b b X y z)/16 := by
    funext y
    by_cases h : ψ y = 0
    · rw [h,zero_mul,zero_mul,zero_div]
    · rw [integral_congr_ae (e y h),integral_div,mul_div_assoc]
  rw [double,lintegral_congr_ae g,← ofReal_integral_eq_lintegral_ofReal (by rw [k]; exact h₂.div_const 16)
    (.of_forall fun y => mul_nonneg (hψ.nonneg y) (integral_nonneg fun z => mul_nonneg (hψ.nonneg z) (s_nonneg W hb hb X y z))),k,
    integral_div,h₃]

theorem both_mass_nonneg (hb : Leg t b) (hψ : Around r δ X ψ) (hr : r < t) (hδ : 0 < δ) (hX : ‖X‖ < t) :
    0 ≤ bothMass ν U v ψ b X := by
  rw [(bothMass_eq W hψ hb hδ hr).2.2]
  refine integral_nonneg fun y => ?_
  by_cases hy : ψ y = 0
  · exact (by rw [hy,zero_mul] : ψ y*_ = 0).ge
  refine mul_nonneg (hψ.nonneg y) (integral_nonneg_of_ae ?_)
  have hn : ∀ᵐ z : Point 2, z ≠ y := compl_mem_ae_iff.mpr (measure_singleton y)
  filter_upwards [hn] with z hz
  by_cases h : ψ z = 0
  · exact (by rw [h,zero_mul] : ψ z*_ = 0).ge
  · exact mul_nonneg (hψ.nonneg z) (both_nonneg W hb hb hX ((hψ.inside y hy).trans_lt hr) ((hψ.inside z h).trans_lt hr)
      (hψ.ne hδ hy).symm (hψ.ne hδ h).symm hz.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
