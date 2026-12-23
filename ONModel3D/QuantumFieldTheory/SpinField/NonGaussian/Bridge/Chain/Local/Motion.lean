module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Lawful

/-! Translations and rotations act on the limit readings, and all laws of the abstract field hold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open scoped Topology ENNReal
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t : ℝ}
  {a b ψ : Point 2 → ℝ} {x y z h : Point 2} {Q : Matrix (Fin 3) (Fin 3) ℝ}

theorem one_injective (x : Point 2) : Function.Injective fun _ : Unit => x := fun _ _ _ => rfl

theorem three_injective (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z) : Function.Injective ![x,y,z] :=
  (spots_three (t := ‖x‖+‖y‖+‖z‖+1) (by linarith only [norm_nonneg y,norm_nonneg z]) (by linarith only [norm_nonneg x,norm_nonneg z])
    (by linarith only [norm_nonneg x,norm_nonneg y]) h₁ h₂ h₃).2

theorem pair_windows (f : (Point 2 → ℝ) → Point 2 → ℝ) (a b : Point 2 → ℝ) : (fun k : Fin 2 => f (![a,b] k)) = ![f a,f b] := by
  funext k; fin_cases k <;> rfl

theorem two_points (f : Point 2 → Point 2) (x y : Point 2) : (fun j : Fin 2 => f (![x,y] j)) = ![f x,f y] := by
  funext k; fin_cases k <;> rfl

theorem three_points (f : Point 2 → Point 2) (x y z : Point 2) : (fun j : Fin 3 => f (![x,y,z] j)) = ![f x,f y,f z] := by
  funext k; fin_cases k <;> rfl

variable (W : World ν η U v)
include W

theorem legs_move (h : Point 2) (a b : Point 2 → ℝ) (x : Point 2) :
    legsValue ν U v (move h a) (move h b) (x+h) = legsValue ν U v a b x := by
  have := gaze_move W.joint (p := ![a,b]) (q := crossLabel) h (one_injective x)
  rwa [pair_windows] at this

theorem cross_move (h : Point 2) (a b : Point 2 → ℝ) (hxy : x ≠ y) :
    crossValue ν U v (move h a) (move h b) (x+h) (y+h) = crossValue ν U v a b x y := by
  have := gaze_move W.joint (p := ![a,b]) (q := crossLabels) h (two_injective hxy)
  rw [pair_windows,two_points (·+h)] at this
  rw [crossValue,crossValue,this,pairing_move,add_sub_add_right_eq_sub]

theorem both_move (h : Point 2) (a b : Point 2 → ℝ) (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z) :
    bothValue ν U v (move h a) (move h b) (x+h) (y+h) (z+h) = bothValue ν U v a b x y z := by
  have := gaze_move W.joint (p := ![a,b]) (q := bothLabels) h (three_injective h₁ h₂ h₃)
  rw [pair_windows,three_points (·+h)] at this
  rw [bothValue,bothValue,this,legs_move W,legs_move W,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]

omit W in
theorem turn_injective (hQ : Q.transpose*Q = 1) : Function.Injective Q.mulVec := fun x y h => by
  have := congrArg Q.transpose.mulVec h
  simpa only [Matrix.mulVec_mulVec,hQ,Matrix.one_mulVec] using this

theorem legs_turn (hQ : Q.transpose*Q = 1) (a b : Point 2 → ℝ) (x : Point 2) :
    legsValue ν U v (fun q => a (Q.mulVec q)) (fun q => b (Q.mulVec q)) x = legsValue ν U v a b (Q.mulVec x) := by
  have := gaze_turn W.joint W.pos W.small (p := ![a,b]) (q := crossLabel) hQ (one_injective x)
  rwa [pair_windows (fun f q => f (Q.mulVec q))] at this

theorem cross_turn (hQ : Q.transpose*Q = 1) (a b : Point 2 → ℝ) (hxy : x ≠ y) :
    crossValue ν U v (fun q => a (Q.mulVec q)) (fun q => b (Q.mulVec q)) x y =
      crossValue ν U v a b (Q.mulVec x) (Q.mulVec y) := by
  have := gaze_turn W.joint W.pos W.small (p := ![a,b]) (q := crossLabels) hQ (two_injective hxy)
  rw [pair_windows (fun f q => f (Q.mulVec q)),two_points Q.mulVec] at this
  rw [crossValue,crossValue,this,pairing_turn W hQ,← Matrix.mulVec_sub,ringValue,profile_turn W .double hQ]

theorem arm_turn (hQ : Q.transpose*Q = 1) (b : Point 2 → ℝ) (hxy : x ≠ y) :
    gaze ν U v (fun _ : Unit => fun q => b (Q.mulVec q)) armLabels ![x,y] =
      gaze ν U v (fun _ : Unit => b) armLabels ![Q.mulVec x,Q.mulVec y] := by
  have := gaze_turn W.joint W.pos W.small (p := fun _ : Unit => b) (q := armLabels) hQ (two_injective hxy)
  rwa [two_points Q.mulVec] at this

theorem continuous_field_w (hb : Leg t b) : ContinuousOn (fun p : Point 2 × Point 2 => (limitField ν U v t).w b p.1 p.2)
    {p | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ p.1 ≠ p.2} :=
  ((continuous_arm W hb).div_const 2).congr fun _ hp => field_w hp.1 hp.2.1 hp.2.2

theorem continuous_field_n (ha : Leg t a) (hb : Leg t b) :
    ContinuousOn (fun p : Point 2 × Point 2 => (limitField ν U v t).n a b p.1 p.2) {p | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ p.1 ≠ p.2} :=
  ((continuous_cross W ha hb).div_const 4).congr fun _ hp => field_n hp.1 hp.2.1 hp.2.2

omit W in
theorem mass_zero {f : Point 2 → ℝ} (h : ∀ y, f y = 0) : mass ψ f = 0 := by
  simp only [mass,h,ENNReal.ofReal_zero,mul_zero,lintegral_zero]

/-- The form of one mark for any two leg windows. -/
theorem lawful_form (ha : Leg t a) (hb : Leg t b) (hx : ‖x‖ < t) (hψ : Mark t x ψ) :
    mass ψ ((limitField ν U v t).w b x) ≠ ⊤ ∧ mass ψ ((limitField ν U v t).n a b x) ≠ ⊤ ∧
      double ψ ψ ((limitField ν U v t).s b b x) ≠ ⊤ ∧
      (limitField ν U v t).A a x^2*(double ψ ψ ((limitField ν U v t).s b b x)).toReal -
        2*(limitField ν U v t).A a x*(mass ψ ((limitField ν U v t).w b x)).toReal*(mass ψ ((limitField ν U v t).n a b x)).toReal +
          (limitField ν U v t).J a a x*(mass ψ ((limitField ν U v t).w b x)).toReal^2 ≤ 0 := by
  obtain ⟨r,δ,hr,hδ,_,hA⟩ := hψ.around hx
  have hψx := hA x (by rw [sub_self,norm_zero]; exact hδ.le)
  refine ⟨by rw [(arm_mass W hb hψx hr hδ hx).1]; exact ENNReal.ofReal_ne_top,
    by rw [(cross_mass W ha hb hψx hr hδ hx).1]; exact ENNReal.ofReal_ne_top,?_,?_⟩
  · by_cases h₀ : b = 0
    · have hs (y z : Point 2) : (limitField ν U v t).s b b x y z = 0 := by
        have := (lawful_s W x y z hb).smul 0 le_rfl b hb
        rw [zero_smul,zero_mul,← h₀] at this
        nth_rw 1 [h₀] at this ⊢
        exact this
      have : double ψ ψ ((limitField ν U v t).s b b x) = 0 := by
        simp only [double,mass_zero (hs _),mul_zero,lintegral_zero]
      rw [this]
      exact ENNReal.zero_ne_top
    · exact (form_pos W hb hb h₀ hx hψ).1
  · by_cases h₀ : a = 0
    · have h₁ : (limitField ν U v t).A a x = 0 := by
        have := (lawful_A W x).smul 0 le_rfl a ha
        simp only [zero_smul,zero_mul,← h₀] at this
        exact this
      have h₂ : (limitField ν U v t).J a a x = 0 := by
        have := (lawful_J W x ha).smul 0 le_rfl a ha
        simp only [zero_mul] at this
        rw [zero_smul] at this
        nth_rw 1 [h₀]
        exact this
      rw [h₁,h₂]
      simp
    · exact (form_pos W ha hb h₀ hx hψ).2

/-- The limit readings satisfy all laws of the abstract field. -/
theorem lawful (ht : 0 < t) : Law (limitField ν U v t) t where
  pos := ht
  measurable_w b hb := field_w_measurable W hb
  measurable_n a b ha hb := field_n_measurable W ha hb
  measurable_s a b ha hb := field_s_measurable W ha hb
  linear_A := lawful_A W
  linear_J b x hb := lawful_J W x hb
  linear_w := lawful_w W
  linear_n b x y hb := lawful_n W x y hb
  linear_s b x y z hb := lawful_s W x y z hb
  symm_J := symmetric_J
  symm_n := symmetric_n W
  symm_s := symmetric_s
  move_A b x h _ _ hx hx' := by
    rw [field_A hx,field_A hx']
    exact gaze_move W.joint (p := fun _ : Unit => b) (q := armLabel) h (one_injective x)
  move_w b x y h _ _ hx hy hx' hy' := by
    by_cases hxy : x = y
    · rw [field_w_off fun h => h.2.2 (by rw [hxy]),field_w_off fun h => h.2.2 hxy]
    · rw [field_w hx hy hxy,field_w hx' hy' fun e => hxy (add_right_cancel e)]
      have := gaze_move W.joint (p := fun _ : Unit => b) (q := armLabels) h (two_injective hxy)
      rw [two_points (·+h)] at this
      rw [this]
  move_n a b x y h _ _ _ _ hx hy hx' hy' := by
    by_cases hxy : x = y
    · rw [field_n_off fun h => h.2.2 (by rw [hxy]),field_n_off fun h => h.2.2 hxy]
    · rw [field_n hx hy hxy,field_n hx' hy' fun e => hxy (add_right_cancel e),cross_move W h a b hxy]
  move_s a b x y z h _ _ _ _ hx hy hz hx' hy' hz' := by
    by_cases hd : x ≠ y ∧ x ≠ z ∧ y ≠ z
    · obtain ⟨h₁,h₂,h₃⟩ := hd
      rw [field_s hx hy hz h₁ h₂ h₃,field_s hx' hy' hz' (fun e => h₁ (add_right_cancel e))
        (fun e => h₂ (add_right_cancel e)) fun e => h₃ (add_right_cancel e),both_move W h a b h₁ h₂ h₃]
    · rw [field_s_off fun k => hd k.2.2.2,field_s_off fun k => hd ⟨fun e => k.2.2.2.1 (by rw [e]),
        fun e => k.2.2.2.2.1 (by rw [e]),fun e => k.2.2.2.2.2 (by rw [e])⟩]
  continuous_A b hb := (continuous_leg W hb).congr fun _ hx => field_A hx
  continuous_J a b ha hb := ((continuous_legs W ha hb).div_const 2).congr fun _ hx => field_J hx
  continuous_w b hb := continuous_field_w W hb
  continuous_n a b ha hb := continuous_field_n W ha hb
  continuous_s a b ha hb := continuous_field_s W ha hb
  positive_A b x hb h₀ hx := by
    rw [field_A hx]
    exact leg_pos W hb h₀ hx
  plain a b x ha hb hx := by
    rw [field_A hx,field_A hx,field_J hx,field_J hx,field_J hx]
    exact plain_limit W ha hb hx
  form a b x ψ ha hb hx hψ := lawful_form W ha hb hx hψ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
