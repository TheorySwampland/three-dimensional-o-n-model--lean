module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Price
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Light

/-! Estimate the distant leg and mark when the local site has
bounded response and total marked response. The two upper comparisons
are used in the same-sign triangle on a ring contained in the panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Bridge.Prediction (region)
open Adaptive (around local_row_far fourPoint_sign density_far near_visit Record amplitude_anti)
open Relative.Probe (frame)
open Critical (slidingConstant slidingConstant_pos)
open Charge.Tail (radius radius_sub)
open NearLeg (width width_pos)
open NearLeg.Mirror (tip tip_dist)
open Qualification (amplitude amplitude_pos)
open Threshold (axial axial_pos axial_antitone boxDensity)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {p A ρ : ℝ}

set_option maxHeartbeats 480000 in
theorem lamp (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3)
    (hM : 16 ≤ M) (A : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {S : Arrival} {n : ℕ} (_ : Fit ν p A M S n) {t x : S.I} {i : ℕ} {v : Site},
      x ∈ S.panel n → ring S i x ⊆ S.panel n → region (S.loc x) (2*2^i) ⊆ domain S →
      v ∈ frame S.o n → (2:ℝ)^i ≤ ‖v-S.loc x‖ →
      Real.sqrt (S.q t) * (state S S.q).visit (S.loc x) (S.loc t) v ≤
        4 / (((2:ℝ)^i)^3 * axial ν (12*2^i)) *
          (axial ν (2^i) * ∑ z ∈ S.panel n, pairResponse S.graph S.q t z x +
            C * width ν p i * ((2:ℝ)^i)^3 * boxDensity ν (2^i) *
              response S.graph S.q t x) := by
  obtain ⟨C,hC,hrow⟩ := local_row_far hν hp hp'
  have hs := slidingConstant_pos
  refine ⟨C*slidingConstant,by positivity,?_⟩
  intro S n h t x i v hx hring hreg hv hfar
  classical
  let G := S.graph
  let J := state S S.q
  have hU := axial_pos hν (12*2^i)
  have hw := (width_pos hν p i).le
  have hq0 := Real.sqrt_nonneg (S.q t)
  have hone (z : S.I) (hz : z ∈ S.panel n) : Real.sqrt (S.q z) = 1 := by
    rw [h.ready.clean hM z hz,Real.sqrt_one]
  let Q := (ring S i x).image S.loc
  have hQ (F : Site → ℝ) : ∑ z ∈ Q, F z = ∑ z ∈ ring S i x, F (S.loc z) :=
    Finset.sum_image h.indexed.injective.injOn
  have hx₀ := Arrival.mem_panel.mp hx
  have h₁ : J.pair (S.loc x) v ≤ 2 * axial ν (2^i) := by
    refine (h.compare.pair le_rfl _ hx₀ _ hv).trans
      (mul_le_mul_of_nonneg_left (Threshold.twoPoint_le_axial_of_norm hν ?_) zero_le_two)
    rw [norm_sub_rev]
    push_cast
    exact hfar
  have h₂ : ∑ z ∈ Q, J.visit (S.loc x) v z ≤
      2 * (C*slidingConstant * width ν p i * ((2:ℝ)^i)^3 * boxDensity ν (2^i)) := by
    refine le_trans (b := 2 * ∑ z ∈ Q, Bridge.fourPoint ν (S.loc x) (S.loc x) v z) ?_ ?_
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      exact h.compare.visit le_rfl _ hx₀ _ hv _ (Arrival.mem_panel.mp (hring hy))
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    calc _ ≤ ∑ z ∈ (box (2*2^i)).image ((S.loc x) + ·), Bridge.fourPoint ν (S.loc x) (S.loc x) v z := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => fourPoint_sign hν _ _ _
          obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
          refine Finset.mem_image.mpr ⟨(S.loc y) - (S.loc x),Critical.mem_box_norm.mpr ?_,by abel⟩
          exact (mem_ring.mp hy).2.trans_eq (by push_cast; ring)
      _ ≤ C * width ν p i * ((2:ℝ)^i)^3 * boxDensity ν (NonGaussian.Charge.Tail.radius (v-(S.loc x))) := hrow i (S.loc x) v hfar
      _ ≤ C * width ν p i * ((2:ℝ)^i)^3 * (slidingConstant * boxDensity ν (2^i)) := by
          refine mul_le_mul_of_nonneg_left (density_far hν (by positivity) ?_) (by positivity)
          have : (((2^i:ℕ)):ℝ) ≤ (NonGaussian.Charge.Tail.radius (v-(S.loc x)):ℝ) := by
            rw [NonGaussian.Charge.Tail.radius_sub,dist_eq_norm]; push_cast; exact hfar
          exact_mod_cast this
      _ = _ := by ring
  have hn := near_visit J (S.loc x) (S.loc t) v Q h₁ h₂
  have hm := ring_mass hν h.indexed h.bounds hx hring hreg
  have e₁ : ∑ z ∈ Q, J.pair (S.loc x) z = around G (ring S i) S.q x := by
    rw [hQ,around]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [response_state h.indexed,hone x hx,hone z (hring hz),one_mul,one_mul]
  have e₂ : Real.sqrt (S.q t) * ∑ z ∈ Q, J.visit (S.loc x) (S.loc t) z ≤ ∑ z ∈ S.panel n, pairResponse G S.q t z x := by
    rw [hQ,Finset.mul_sum]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun z hz => ?_)) (Finset.sum_le_sum_of_subset_of_nonneg
      hring fun z _ _ => pairResponse_nonneg _ h.ready.nonneg _ _ _)
    rw [pairResponse_state h.indexed,hone z (hring hz),h.ready.clean hM x hx,mul_one,mul_one]
  have e₃ : Real.sqrt (S.q t) * J.pair (S.loc x) (S.loc t) = response G S.q t x := by
    rw [response_state h.indexed,hone x hx,mul_one,J.pair_comm]
  have hvis : 0 ≤ J.visit (S.loc x) (S.loc t) v := J.nonneg _
  rw [e₁] at hn
  have hP : 0 < ((2:ℝ)^i)^3 * axial ν (12*2^i) / 2 := by positivity
  set R := ((2:ℝ)^i)^3 * axial ν (12*2^i)
  set U := axial ν (2^i)
  set B := C*slidingConstant * width ν p i * ((2:ℝ)^i)^3 * boxDensity ν (2^i)
  rw [show 4/R = (R/2)⁻¹ * 2 by rw [inv_div]; ring, mul_assoc,inv_mul_eq_div,
    le_div_iff₀ hP,mul_comm]
  calc _ ≤ around G (ring S i) S.q x * (Real.sqrt (S.q t) * J.visit (S.loc x) (S.loc t) v) :=
          mul_le_mul_of_nonneg_right hm (mul_nonneg hq0 hvis)
    _ = Real.sqrt (S.q t) * (around G (ring S i) S.q x * J.visit (S.loc x) (S.loc t) v) := by ring
    _ ≤ Real.sqrt (S.q t) * (2*U * ∑ z ∈ Q, J.visit (S.loc x) (S.loc t) z +
        2*B * J.pair (S.loc x) (S.loc t)) := mul_le_mul_of_nonneg_left hn hq0
    _ = 2 * (U * (Real.sqrt (S.q t) * ∑ z ∈ Q, J.visit (S.loc x) (S.loc t) z) +
        B * (Real.sqrt (S.q t) * J.pair (S.loc x) (S.loc t))) := by ring
    _ ≤ _ := by
      rw [e₃]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left e₂ (axial_pos hν _).le) le_rfl) zero_le_two

/-- An active endpoint with controlled leg and marked leg at all sites
of the test set. -/
structure Lit (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : Arrival)
    (n : ℕ) (Pool : Set S.I) (t : S.I) (l : ℕ) (H : ℝ) : Prop where
  nonneg : 0 ≤ H
  inside : ∀ x ∈ Pool, ∀ e : Site, ‖e‖ ≤ (l:ℝ) → S.loc x + e ∈ frame S.o n
  leg : ∀ x ∈ Pool, Real.sqrt (S.q t) * (state S S.q).pair (S.loc x) (S.loc t) ≤ H
  mark : ∀ x ∈ Pool, ∀ y ∈ Pool, (l:ℝ) ≤ dist (tip l 0 (S.loc y)) (S.loc x) →
    Real.sqrt (S.q t) * (state S S.q).visit (S.loc x) (S.loc t) (tip l 0 (S.loc y)) ≤
      72 * amplitude ν (l/4) * H

/-- The sites of the ball where the leg and the marks of the active vertex are at most w times
their means. -/
def light (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : Arrival) (v : ℕ) (ρ w : ℝ) : Set S.I :=
  {x | x ∈ ball S v ρ ∧ response S.graph S.q S.a x ≤ w * (S.row v / ((2:ℝ)^v)^3) ∧
    ∑ z ∈ S.panel v, pairResponse S.graph S.q S.a z x ≤ w * (amplitude ν (2^v) * S.row v)}

/-- The leg and the marks of the active vertex at the light sites. -/
theorem light_lit (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (A : ℝ) : ∃ (K : ℝ) (s₀ : ℕ), 0 ≤ K ∧ ∀ (S : Arrival) (v : ℕ) (_ : Fit ν p A M S v)
      (s : ℕ) (w : ℝ), s₀ ≤ s → s ≤ v → 0 ≤ w → Lit ν S v
        (light ν S v ρ w) S.a (2^(v-s)) (K * (((2:ℝ)^s)^6 * (w * (S.row v / ((2:ℝ)^v)^3)))) := by
  obtain ⟨C,hC,hlamp⟩ := lamp hν hp hp' hM A
  obtain ⟨s₁,hs₁⟩ := pow_unbounded_of_one_lt (2/(16-ρ)) one_lt_two
  refine ⟨4*A^2*(1+C)+1,s₁+4,by positivity,fun S v h s w hs hsv hw => ?_⟩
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
  have hK : 1 ≤ 4*A^2*(1+C)+1 := by nlinarith [mul_nonneg (sq_nonneg A) (by positivity : 0 ≤ 1+C)]
  have hpan {x : S.I} (hx : x ∈ ball S v ρ) : x ∈ S.panel v := ball_panel hρ S v hx
  refine ⟨by positivity,fun x hx e he => ?_,fun x hx => ?_,fun x hx y hy hd => ?_⟩
  · refine near_frame hin hx.1 ?_
    rw [add_sub_cancel_left]
    push_cast at he
    linarith [show (0:ℝ) < 2^i by positivity]
  · have h₁ := hx.2.1
    rw [response_state h.indexed,h.ready.clean hM x (hpan hx.1),Real.sqrt_one,mul_one,
      Relative.Weak.State.pair_comm] at h₁
    refine h₁.trans ?_
    calc w * (S.row v / ((2:ℝ)^v)^3) ≤ ((2:ℝ)^s)^6 * (w * (S.row v / ((2:ℝ)^v)^3)) :=
          le_mul_of_one_le_left (by positivity) (one_le_pow₀ hY)
      _ ≤ _ := le_mul_of_one_le_left hE hK
  · have hxP := hpan hx.1
    have hbox : tip (2^i) 0 (S.loc y) ∈ frame S.o v := near_frame hin hy.1 (by
      rw [← dist_eq_norm,tip_dist]
      push_cast
      linarith [show (0:ℝ) < 2^i by positivity])
    refine (hlamp h (t := S.a) (i := i) hxP
      (ring_panel hin hx.1) ((ball_region hin hx.1).trans (frame_domain hM h.ready)) hbox (by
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
      Finset.sum_nonneg fun z _ => pairResponse_nonneg _ h.ready.nonneg ..
    have hα₀ : 0 ≤ response S.graph S.q S.a x := response_nonneg ..
    have hs₀ := add_nonneg (mul_nonneg (axial_pos hν (2^i)).le hμ₀) (mul_nonneg (show 0 ≤ C * NearLeg.width ν p i *
      ((2:ℝ)^i)^3 * boxDensity ν (2^i) by positivity) hα₀)
    set b := amplitude ν (2^v)
    set g := axial ν (2^v)
    calc _ ≤ 4 / (((2:ℝ)^i)^3 * g) * (A^2*((2:ℝ)^s)^3*g * (w*(b*S.row v)) +
          C * (A*((2:ℝ)^s)^3*b) * ((2:ℝ)^i)^3 * (A*((2:ℝ)^s)^3*g) * (w*(S.row v/((2:ℝ)^v)^3))) := by
          have k₁ := hx.2.2
          have k₂ := hx.2.1
          gcongr
      _ = 4*A^2*(1+C)*b*E := by
          simp only [E]
          rw [hv]
          field_simp
      _ ≤ (4*A^2*(1+C)+1)*b*E := by nlinarith [mul_nonneg hb.le hE]
      _ ≤ (72*amplitude ν (2^i/4)) * ((4*A^2*(1+C)+1)*E) := by
          have : 0 ≤ (4*A^2*(1+C)+1)*E := by positivity
          calc _ = b*((4*A^2*(1+C)+1)*E) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) this
      _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
