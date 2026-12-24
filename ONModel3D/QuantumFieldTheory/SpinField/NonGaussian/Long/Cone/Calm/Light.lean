module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Lamp
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Square
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Near

/-! The light sites of an arrival state. At such a site the leg and the mean mark of the active
vertex are at most a multiple of their means over the panel. The separated tuples of light sites have
a price with the active vertex as end, although this vertex is not local. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Adaptive
open Threshold (axial axial_pos axial_antitone boxDensity)
open Height.Wave (Space)
open State (Arrival place)
open Relative.Probe (lifted_points)
open NearLeg (width_pos)
open NearLeg.Mirror (tip tip_dist)
open Qualification (amplitude amplitude_pos)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {ρ p A : ℝ}

/-- The sites of the ball where the leg and the marks of the active vertex are at most w times
their means. -/
def light (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : Arrival) (v : ℕ) (ρ w : ℝ) : Set ↥S.box :=
  {x | x ∈ ball S v ρ ∧ response S.graph S.q S.a x ≤ w * (S.row v / ((2:ℝ)^v)^3) ∧
    ∑ z ∈ S.panel v, pairResponse S.graph S.q S.a z x ≤ w * (amplitude ν (2^v) * S.row v)}

/-- The leg and the marks of the active vertex at the light sites. -/
theorem light_lit (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (A : ℝ) : ∃ (K : ℝ) (s₀ : ℕ), 0 ≤ K ∧ ∀ (S : Arrival) (v : ℕ) (h : Fit ν p A M S v)
      (s : ℕ) (w : ℝ), s₀ ≤ s → s ≤ v → 0 ≤ w → Lit ν h.ready.intact.origin S.q (S.panel v)
        (light ν S v ρ w) S.a (2^(v-s)) (K * (((2:ℝ)^s)^6 * (w * (S.row v / ((2:ℝ)^v)^3)))) := by
  obtain ⟨C,hC,hlamp⟩ := lamp hν hp hp'
  obtain ⟨s₁,hs₁⟩ := pow_unbounded_of_one_lt (2/(16-ρ)) one_lt_two
  refine ⟨2*A^2*(1+C)+1,s₁+4,by positivity,fun S v h s w hs hsv hw => ?_⟩
  have hρ₀ : 0 < 16-ρ := by linarith
  have hiv : (v-s)+s = v := Nat.sub_add_cancel hsv
  set i := v-s
  have hr : 0 < S.row v := h.ready.row_pos
  have hN : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  have hb := amplitude_pos hν (2^v)
  have hg := axial_pos hν (2^v)
  have hY : (1:ℝ) ≤ 2^s := one_le_pow₀ one_le_two
  have hv : (2:ℝ)^v = 2^i*2^s := by rw [← pow_add,hiv]
  have hin : 2*(2:ℝ)^i < (16-ρ)*2^v := by
    have h₁ : 2 < (16-ρ)*2^s := by
      rw [div_lt_iff₀ hρ₀] at hs₁
      have : (2:ℝ)^s₁ ≤ 2^s := pow_le_pow_right₀ one_le_two (by omega)
      nlinarith
    rw [hv]
    nlinarith [show (0:ℝ) < 2^i by positivity]
  set E : ℝ := ((2:ℝ)^s)^6 * (w * (S.row v / ((2:ℝ)^v)^3))
  have hE : 0 ≤ E := by positivity
  have hK : 1 ≤ 2*A^2*(1+C)+1 := by nlinarith [mul_nonneg (sq_nonneg A) (by positivity : 0 ≤ 1+C)]
  have hpan {x : ↥S.box} (hx : x ∈ ball S v ρ) : x ∈ S.panel v := ball_panel hρ S v hx
  refine ⟨by positivity,fun x hx e he => ?_,fun x hx => ?_,fun x hx y hy hd => ?_⟩
  · rw [lifted_points (frame_box h.ready hM)]
    refine near_frame hin hx.1 ?_
    rw [add_sub_cancel_left]
    push_cast at he
    linarith [show (0:ℝ) < 2^i by positivity]
  · have h₁ := hx.2.1
    rw [response_state h.ready.intact.origin,h.pristine.clean x (hpan hx.1),Real.sqrt_one,mul_one,
      Relative.Weak.State.pair_comm] at h₁
    refine h₁.trans ?_
    calc w * (S.row v / ((2:ℝ)^v)^3) ≤ ((2:ℝ)^s)^6 * (w * (S.row v / ((2:ℝ)^v)^3)) :=
          le_mul_of_one_le_left (by positivity) (one_le_pow₀ hY)
      _ ≤ _ := le_mul_of_one_le_left hE hK
  · have hxP := hpan hx.1
    have hbox : tip (2^i) 0 y.val ∈ S.box := frame_box h.ready hM (near_frame hin hy.1 (by
      rw [← dist_eq_norm,tip_dist]
      push_cast
      linarith [show (0:ℝ) < 2^i by positivity]))
    refine (hlamp h.ready.intact.origin (i := i) h.ready.intact.nonneg h.ready.intact.upper h.pristine hxP
      (ring_panel hin hx.1) ((ball_region hin hx.1).trans (frame_box h.ready hM)) hbox (by
        rw [← dist_eq_norm]; exact_mod_cast hd)).trans ?_
    have hA₁ := h.record.one
    have hR : (0:ℝ) < ((2:ℝ)^i)^3 := by positivity
    have e₁ : axial ν (2^v) ≤ axial ν (12*2^i) := axial_antitone hν (by
      rw [← hiv,pow_add,mul_comm]
      refine Nat.mul_le_mul_left _ ?_
      calc 12 ≤ 2^4 := by norm_num
        _ ≤ 2^s := Nat.pow_le_pow_right (by norm_num) (by omega))
    have e₂ := h.record.axial_top hiv
    have e₃ := h.record.width_cube hν hp'.le hiv
    have e₄ := h.record.density i s hiv
    have e₅ : amplitude ν (2^v) ≤ amplitude ν (2^i/4) := amplitude_anti hν
      ((Nat.div_le_self _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hw₀ := (width_pos hν p i).le
    have hd₀ : 0 ≤ boxDensity ν (2^i) := (Threshold.boxDensity_pos hν (by positivity)).le
    have hμ₀ : 0 ≤ ∑ z ∈ S.panel v, pairResponse S.graph S.q S.a z x :=
      Finset.sum_nonneg fun z _ => pairResponse_nonneg _ h.ready.intact.nonneg ..
    have hα₀ : 0 ≤ response S.graph S.q S.a x := response_nonneg ..
    have hs₀ := add_nonneg (mul_nonneg (axial_pos hν (2^i)).le hμ₀) (mul_nonneg (show 0 ≤ C * NearLeg.width ν p i *
      ((2:ℝ)^i)^3 * boxDensity ν (2^i) by positivity) hα₀)
    set b := amplitude ν (2^v)
    set g := axial ν (2^v)
    calc _ ≤ 2 / (((2:ℝ)^i)^3 * g) * (A^2*((2:ℝ)^s)^3*g * (w*(b*S.row v)) +
          C * (A*((2:ℝ)^s)^3*b) * ((2:ℝ)^i)^3 * (A*((2:ℝ)^s)^3*g) * (w*(S.row v/((2:ℝ)^v)^3))) := by
          have k₁ := hx.2.2
          have k₂ := hx.2.1
          gcongr
      _ = 2*A^2*(1+C)*b*E := by
          simp only [E]
          rw [hv]
          field_simp
      _ ≤ (2*A^2*(1+C)+1)*b*E := by nlinarith [mul_nonneg hb.le hE]
      _ ≤ (72*amplitude ν (2^i/4)) * ((2*A^2*(1+C)+1)*E) := by
          have : 0 ≤ (2*A^2*(1+C)+1)*E := by positivity
          calc _ = b*((2*A^2*(1+C)+1)*E) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) this
      _ = _ := by ring

/-- The price of a distant end in the units of the record scale. -/
theorem distance_le (hν : IsFreeBoundaryState betaChi ν) {v : ℕ} (h : Record ν p A v) {C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H) {s : ℕ} (hs : s + 2 ≤ v) : distance ν C (2^(v-s)) H ≤
      C * (9217*A^2) * ((2:ℝ)^s)^3 * (H / axial ν (2^v)) := by
  have hg := axial_pos hν (2^v)
  have hl := axial_pos hν (2^(v-s))
  have hA := h.one
  have hA₂ : 1 ≤ A^2 := one_le_pow₀ hA
  have hY : (1:ℝ) ≤ 2^s := one_le_pow₀ one_le_two
  have hY₃ : (1:ℝ) ≤ ((2:ℝ)^s)^3 := one_le_pow₀ hY
  have e₀ : 2^(v-s)/4 = 2^(v-s-2) := by
    rw [show v-s = (v-s-2)+2 by omega,pow_add]
    simp
  have e₁ : axial ν (2^v) ≤ axial ν (2^(v-s)) :=
    axial_antitone hν (Nat.pow_le_pow_right (by norm_num) (by omega))
  have e₂ : amplitude ν (2^(v-s)/4) ≤ 2*(64*A^2*((2:ℝ)^s)^3*axial ν (2^v)) := by
    rw [e₀]
    refine (amplitude_le hν _).trans ?_
    have h₁ := h.axial_top (show (v-s-2)+(s+2) = v by omega)
    rw [show ((2:ℝ)^(s+2))^3 = 64*((2:ℝ)^s)^3 by rw [pow_add]; ring] at h₁
    have h₂ : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    exact mul_le_mul h₂ (h₁.trans_eq (by ring)) (axial_pos hν _).le (by norm_num)
  have hb := (amplitude_pos hν (2^(v-s)/4)).le
  have e₃ : 72*amplitude ν (2^(v-s)/4)/axial ν (2^(v-s)) + 1 ≤ 9217*A^2*((2:ℝ)^s)^3 := by
    have h₁ : 72*amplitude ν (2^(v-s)/4)/axial ν (2^(v-s)) ≤ 9216*(A^2*((2:ℝ)^s)^3) := by
      rw [div_le_iff₀ hl]
      calc _ ≤ 72*(2*(64*A^2*((2:ℝ)^s)^3*axial ν (2^v))) := mul_le_mul_of_nonneg_left e₂ (by norm_num)
        _ = 9216*(A^2*((2:ℝ)^s)^3)*axial ν (2^v) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left e₁ (by positivity)
    nlinarith [one_le_mul_of_one_le_of_one_le hA₂ hY₃]
  unfold distance
  calc _ ≤ C * (9217*A^2*((2:ℝ)^s)^3) * (H / axial ν (2^v)) := by
        have h₁ : H / axial ν (2^(v-s)) ≤ H / axial ν (2^v) := div_le_div_of_nonneg_left hH hg e₁
        have h₂ : 0 ≤ H / axial ν (2^(v-s)) := div_nonneg hH hl.le
        have h₃ : 0 ≤ 72*amplitude ν (2^(v-s)/4)/axial ν (2^(v-s)) + 1 := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left e₃ hC) h₁ h₂ (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
