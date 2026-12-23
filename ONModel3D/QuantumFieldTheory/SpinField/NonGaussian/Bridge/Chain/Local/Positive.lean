module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.PositiveTime
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.PositiveZero
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.PositiveCross
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Vicinity
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Growth

/-! The word of two legs at one double never vanishes in the scaling limit. Otherwise it vanishes for all legs in one small ball. The time in a window near the origin then has mean zero, but the crossed mark with a second window in the same ball is positive, against the bound of the third moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open scoped Topology
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t : ℝ}
  {a b : Point 2 → ℝ} {x : Point 2} (W : World ν η U v)
include W

/-- Two legs from nonzero windows to one double have a strictly positive limit. -/
theorem legs_positive (ha : Leg t a) (hb : Leg t b) (ha₀ : a ≠ 0) (hb₀ : b ≠ 0) (hx : ‖x‖ < t) :
    0 < legsValue ν U v a b x := by
  by_contra! hn
  have h : legsValue ν U v a b x = 0 := le_antisymm hn ((good_legs W ha hb).nonneg W.joint (fun k => by
    fin_cases k; exacts [ha.nonneg,hb.nonneg]) (spots_one hx))
  obtain ⟨p₀,hp₀⟩ := Function.support_nonempty_iff.mpr ha₀
  obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp ha.continuous.isOpen_support p₀ hp₀
  set s := p₀-x with hs
  have hT : 0 < ‖s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (leg_ne ha hp₀ hx))
  set T := ‖s‖ with hT'
  set ρ := min R T/8 with hρ'
  have hρ : 0 < ρ := by positivity
  have hρR : 8*ρ ≤ R := by linarith only [min_le_left R T,hρ']
  have hρT : 8*ρ ≤ T := by linarith only [min_le_right R T,hρ']
  have far {Y : Point 2} (hY : ‖Y-s‖ < 3*ρ+ρ/2) : T-(3*ρ+ρ/2) < ‖Y‖ := by
    have := norm_sub_norm_le s (s-Y)
    rw [sub_sub_cancel,norm_sub_rev s Y] at this
    linarith only [this,hY]
  -- the word vanishes for all sites near the origin and all legs near s
  have zero {X Y V : Point 2} (hX : ‖X‖ < ρ) (hY : ‖Y-s‖ < 3*ρ+ρ/2) (hV : ‖V-s‖ < 3*ρ+ρ/2) (hYV : Y ≠ V) :
      tripod ν U v Y V X = 0 := by
    have hYX : Y ≠ X := fun he => by
      have := far hY
      rw [he] at this
      linarith only [this,hX,hρT,hρ]
    have hVX : V ≠ X := fun he => by
      have := far hV
      rw [he] at this
      linarith only [this,hX,hρT,hρ]
    have mem {Z : Point 2} (hZ : ‖Z-s‖ < 3*ρ+ρ/2) : a (Z+(x-X)) ≠ 0 := by
      refine hball (mem_ball_iff_norm.mpr ?_)
      have e : Z+(x-X)-p₀ = (Z-s)-X := by rw [hs]; abel
      rw [e]
      linarith only [norm_sub_le (Z-s) X,hZ,hX,hρR,hρ]
    have k := tripod_zero_same W ha hb hb₀ hx h (mem hY) (mem hV) fun he => hYV (add_right_cancel he)
    have m := tripod_move W hYV hYX hVX (x-X)
    rwa [add_sub_cancel,k,eq_comm] at m
  let c₁ : Point 2 := (1+2*ρ/T) • s
  let c₂ : Point 2 := (1-2*ρ/T) • s
  have hq : 2*ρ/T ≤ 1 := (div_le_one hT).mpr (by linarith only [hρT,hρ])
  have hq₀ : 0 ≤ 2*ρ/T := by positivity
  have n₁ : ‖c₁‖ = T+2*ρ := by
    change ‖(1+2*ρ/T) • s‖ = _
    rw [norm_smul,Real.norm_of_nonneg (by linarith only [hq₀]),← hT']
    field_simp
  have n₂ : ‖c₂‖ = T-2*ρ := by
    change ‖(1-2*ρ/T) • s‖ = _
    rw [norm_smul,Real.norm_of_nonneg (by linarith only [hq]),← hT']
    field_simp
  have d₁ : ‖c₁-s‖ = 2*ρ := by
    have e : c₁-s = (2*ρ/T) • s := by change (1+2*ρ/T) • s-s = _; rw [add_smul,one_smul,add_sub_cancel_left]
    rw [e,norm_smul,Real.norm_of_nonneg hq₀,← hT']
    field_simp
  have d₂ : ‖c₂-s‖ = 2*ρ := by
    have e : c₂-s = -((2*ρ/T) • s) := by change (1-2*ρ/T) • s-s = _; rw [sub_smul,one_smul]; abel
    rw [e,norm_neg,norm_smul,Real.norm_of_nonneg hq₀,← hT']
    field_simp
  obtain ⟨π,hπ⟩ := exists_peak (0:Point 2) hρ
  obtain ⟨ψ,hψ⟩ := exists_peak c₂ hρ
  obtain ⟨β,hβ⟩ := exists_peak c₁ hρ
  have πn {X : Point 2} (hX : π X ≠ 0) : ‖X‖ < ρ := by simpa only [sub_zero] using hπ.near X hX
  have ψn {Y : Point 2} (hY : ψ Y ≠ 0) : T-3*ρ ≤ ‖Y‖ ∧ ‖Y‖ ≤ T-ρ ∧ ‖Y-s‖ < 3*ρ+ρ/2 := by
    have k₁ := hψ.near Y hY
    have k₂ := norm_sub_norm_le c₂ (c₂-Y)
    rw [sub_sub_cancel,norm_sub_rev c₂ Y] at k₂
    have k₃ := norm_le_norm_add_norm_sub' Y c₂
    have k₄ := norm_sub_le_norm_sub_add_norm_sub Y c₂ s
    exact ⟨by linarith only [k₁,k₂,n₂],by linarith only [k₁,k₃,n₂],by linarith only [k₁,k₄,d₂,hρ]⟩
  have βn {V : Point 2} (hV : β V ≠ 0) : T ≤ ‖V‖ ∧ ‖V-s‖ < 3*ρ+ρ/2 := by
    have k₁ := hβ.near V hV
    have k₂ := norm_sub_norm_le c₁ (c₁-V)
    rw [sub_sub_cancel,norm_sub_rev c₁ V] at k₂
    have k₄ := norm_sub_le_norm_sub_add_norm_sub V c₁ s
    exact ⟨by linarith only [k₁,k₂,n₁,hρ],by linarith only [k₁,k₄,d₁,hρ]⟩
  have hβl : Leg T β := ⟨hβ.continuous,hβ.nonneg,HasCompactSupport.intro (isCompact_closedBall c₁ ρ) fun V hV => by
    by_contra hne
    exact hV (mem_closedBall_iff_norm.mpr (hβ.near V hne).le),fun V hV => (βn hV).1⟩
  have hπs : Spread (T-ρ) π := ⟨hπ.continuous,hπ.nonneg,fun X hX => by linarith only [πn hX,hρT,hρ]⟩
  have hψs : Spread (T-ρ) ψ := ⟨hψ.continuous,hψ.nonneg,fun Y hY => (ψn hY).2.1⟩
  have hf : Far ρ π ψ := fun X Y hX hY => by
    rw [dist_comm,dist_eq_norm]
    linarith only [norm_sub_norm_le Y X,πn hX,(ψn hY).1,hρT,hρ]
  have hr : T-ρ < T := by linarith only [hρ]
  have hXT {X : Point 2} (hX : π X ≠ 0) : ‖X‖ < T := by linarith only [πn hX,hρT,hρ]
  have hz : ∫ X, π X*(legsValue ν U v β β X/2) = 0 := by
    refine integral_eq_zero_of_ae (.of_forall fun X => ?_)
    change π X*(legsValue ν U v β β X/2) = 0
    by_cases hX : π X = 0
    · rw [hX,zero_mul]
    have e : legsValue ν U v β β X = 0 := by
      rw [(legs_product W hβl hβl (hXT hX)).2]
      refine integral_eq_zero_of_ae (ae_off_diagonal.mono fun r hr => ?_)
      change β r.1*β r.2*tripod ν U v r.1 r.2 X = 0
      by_cases k₁ : β r.1 = 0
      · rw [k₁,zero_mul,zero_mul]
      by_cases k₂ : β r.2 = 0
      · rw [k₂,mul_zero,zero_mul]
      rw [zero (πn hX) (βn k₁).2 (βn k₂).2 hr,mul_zero]
    rw [e,zero_div,mul_zero]
  have hle := cross_vanish W hπs hπ.nonzero hψs hf hβl hr hρ hz
  have hcross {X Y : Point 2} (hX : π X ≠ 0) (hY : ψ Y ≠ 0) : 0 < crossValue ν U v β β X Y :=
    cross_positive W hβl hβ.nonzero (hXT hX) (by linarith only [(ψn hY).2.1,hρ]) (fun he => by
      have := (ψn hY).1
      rw [← he] at this
      linarith only [this,πn hX,hρT,hρ]) fun V hV => zero (πn hX) (ψn hY).2.2 (βn hV).2 fun he => by
        have := (ψn hY).2.1
        rw [he] at this
        linarith only [this,(βn hV).1,hρ]
  have hin {X : Point 2} (hX : π X ≠ 0) : 0 < ∫ y, ψ y*crossValue ν U v β β X y := by
    have hi := (crossMass_eq W (hψs.around hf hX) hβl hβl hρ hr (hπs.inside X hX)).1
    have hn : 0 ≤ fun y => ψ y*crossValue ν U v β β X y := fun y => by
      by_cases hy : ψ y = 0
      · exact (by rw [hy,zero_mul] : ψ y*crossValue ν U v β β X y = 0).ge
      · exact mul_nonneg (hψ.nonneg y) (hcross hX hy).le
    rw [integral_pos_iff_support_of_nonneg hn hi]
    have e : (Function.support fun y => ψ y*crossValue ν U v β β X y) = Function.support ψ := by
      ext y
      simp only [Function.mem_support]
      exact ⟨left_ne_zero_of_mul,fun hy => mul_ne_zero hy (hcross hX hy).ne'⟩
    rw [e]
    exact hψ.continuous.isOpen_support.measure_pos _ (Function.support_nonempty_iff.mpr hψ.nonzero)
  have C := cast hπs hπ.nonzero hψs hψs hβl hβl hf hf hr hρ
  have hi : Integrable fun X => π X*((∫ y, ψ y*crossValue ν U v β β X y)/4) := C.integrable fun X hX =>
    (continuousAt_seq fun Y hY => (cross_mass W hβl hβl (C.mark_closed hX 0) hr hρ ((C.closed hX).trans_lt hr)).2 Y hY).div_const 4
  have hn' : 0 ≤ fun X => π X*((∫ y, ψ y*crossValue ν U v β β X y)/4) := fun X => by
    by_cases hX : π X = 0
    · exact (by rw [hX,zero_mul] : π X*((∫ y, ψ y*crossValue ν U v β β X y)/4) = 0).ge
    · exact mul_nonneg (hπ.nonneg X) (div_nonneg (hin hX).le (by norm_num))
  have hpos : 0 < ∫ X, π X*((∫ y, ψ y*crossValue ν U v β β X y)/4) := by
    rw [integral_pos_iff_support_of_nonneg hn' hi]
    have e : (Function.support fun X => π X*((∫ y, ψ y*crossValue ν U v β β X y)/4)) = Function.support π := by
      ext X
      simp only [Function.mem_support]
      exact ⟨left_ne_zero_of_mul,fun hX => mul_ne_zero hX (div_pos (hin hX) (by norm_num)).ne'⟩
    rw [e]
    exact hπ.continuous.isOpen_support.measure_pos _ (Function.support_nonempty_iff.mpr hπ.nonzero)
  exact hle.not_gt hpos

/-- The pair of two nonzero legs in the limit field is positive. -/
theorem limit_full (ha : Leg t a) (hb : Leg t b) (ha₀ : a ≠ 0) (hb₀ : b ≠ 0) (hx : ‖x‖ < t) :
    0 < (limitField ν U v t).J a b x := by
  rw [field_J hx]
  exact half_pos (legs_positive W ha hb ha₀ hb₀ hx)

/-- The window of a compact set away from the origin has a positive pair of legs. -/
theorem tower_full {K : Set (Point 2)} (hK : IsCompact K) (hn : K.Nonempty) (hc : ∀ q ∈ K, 4*t ≤ ‖q‖) (ht : 0 < t) :
    0 < (limitField ν U v t).J (tower K t (1/2)) (tower K t (1/2)) 0 := by
  have hl : Leg t (tower K t (1/2)) := (tower_leg hK hn hc ht (by norm_num)).weaken (by linarith only [ht])
  have h₀ := tower_nonzero (K := K) hn ht
  exact limit_full W hl hl h₀ h₀ (by rw [norm_zero]; exact ht)

/-- The limit field is a complete frame once its centred times have nonnegative squares. -/
theorem limit_frame {K : Set (Point 2)} (hK : IsCompact K) (hn : K.Nonempty) (hc : ∀ q ∈ K, 4*t ≤ ‖q‖) (ht : 0 < t)
    (hT : Timed (limitField ν U v t) t) : Frame (limitField ν U v t) K t :=
  ⟨lawful W ht,hT,lawful_near W ht,hK,hn,hc,tower_full W hK hn hc ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
