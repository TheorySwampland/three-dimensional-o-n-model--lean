module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Definition
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-! # The first record and its exponent losses

Only increments at one temperature enter the argument. In particular
the estimate for the last test uses the preceding grid point and
does not accumulate a rounding error at every step.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power

variable {α e ε : ℝ} {Q D : ℝ → ℝ} {J f : ℕ}

@[simp] theorem x_zero (J : ℕ) : x J 0 = 0 := by simp [x]

theorem x_step (J j : ℕ) : x J (j+1) - x J j = (J : ℝ)⁻¹ := by
  rw [x, x, ← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_div]

theorem x_le {i j : ℕ} (h : i ≤ j) (J : ℕ) : x J i ≤ x J j :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

theorem x_nonneg (J j : ℕ) : 0 ≤ x J j :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem x_last (hJ : 0 < (J : ℝ)⁻¹) : x J J = 1 :=
  div_self (inv_pos.mp hJ).ne'

@[simp] theorem Profile.k_zero (h : Profile α e Q D) (ε : ℝ) : k Q D ε 0 = 0 := by
  simp [k, P, h.d0, h.q0]

theorem Profile.increment (h : Profile α e Q D) (ha : 0 < α)
    (hε : 0 < ε) (hε' : ε ≤ α) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    v-u-3*e ≤ k Q D ε v - k Q D ε u ∧
      k Q D ε v - k Q D ε u ≤ 2*(v-u) + 3*e := by
  have a := h.qLower u v hu huv hv
  have l := h.dLower u v hu huv hv
  have b := h.dUpper u v hu huv hv
  have he := mul_nonneg hε.le (sub_nonneg.mpr huv)
  have he' := mul_le_mul_of_nonneg_right hε' (sub_nonneg.mpr huv)
  have hp := mul_nonneg ha.le (sub_nonneg.mpr huv)
  unfold k P
  constructor
  · linarith only [a,l,he',hp]
  · linarith only [a,b,he,hp]

theorem Profile.dominates (h : Profile α e Q D) (hε : 0 < ε) (hε' : ε ≤ α)
    (he' : e ≤ ε*(J : ℝ)⁻¹/100) {j : ℕ} (hj : x J j ≤ 1) :
    Q (x J j) ≤ k Q D ε (x J j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hp
  · rw [x_zero, h.k_zero, h.q0]
  have h₀ := x_nonneg J j
  have hd := h.dLower 0 _ le_rfl h₀ hj
  rw [h.d0, h.q0] at hd
  have hx : (J : ℝ)⁻¹ ≤ x J j := by
    simpa [x,one_div] using x_le (show 1 ≤ j from hp) J
  unfold k P
  linarith only [hd, mul_le_mul_of_nonneg_left hx hε.le, he',
    mul_le_mul_of_nonneg_right hε' h₀, mul_nonneg hε.le h₀]

private theorem middle (h : Profile α e Q D) (ha : 0 < α)
    (hε : 0 < ε) {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1 - α/4) :
    2*d D ε - 3 + 3*z - Q z - k Q D ε z ≤ -α^2/2 + 3*ε + 2*e := by
  have hz' : z ≤ 1 := by linarith only [hu,ha]
  have hm := h.dUpper z 1 hz hz' le_rfl
  have hs := mul_le_mul_of_nonneg_left hu ha.le
  unfold d k P
  linarith only [hm,hs,mul_le_mul_of_nonneg_left hz' hε.le]

private theorem endpoint (h : Profile α e Q D) (hε : 0 < ε) (he : 0 ≤ e)
    (hb : 4*ε + 9*e + 2*(J : ℝ)⁻¹ < α/2) (hJ : 0 < (J : ℝ)⁻¹) :
    0 < d D ε + ε ∧ d D ε < 3/2 ∧
      d D ε + ε ≤ k Q D ε (x J J) ∧
      ∀ j : ℕ, j ≤ J → k Q D ε (x J j) ≤ d D ε + ε + 2*(J : ℝ)⁻¹ + 4*e →
        x J j ≤ 1 - α/4 := by
  have ha : 0 < α := by linarith only [hb,hε,he,hJ]
  have he' : ε ≤ α := by linarith only [hb,hε,he,hJ]
  have ha' := h.dLower 0 1 le_rfl zero_le_one le_rfl
  have hq := h.qLower 0 1 le_rfl zero_le_one le_rfl
  have hd := h.dUpper 0 1 le_rfl zero_le_one le_rfl
  rw [h.q0, h.d0] at ha'
  rw [h.q0] at hq
  rw [h.d0] at hd
  rw [x_last hJ]
  unfold d k P
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [ha',hq,hb,hε,he,hJ]
  · linarith only [hd,hb,hε,he,hJ]
  · linarith only [ha',hb,hε,he,hJ]
  intro j hj hj'
  have hu := (x_le hj J).trans_eq (x_last hJ)
  have hu' := (h.increment ha hε he' (x_nonneg J j) hu le_rfl).2
  unfold k P at hu'
  linarith only [ha',hb,hε,he,hJ,hu',hj']

private theorem budget (ha : 0 < α) (ha' : α ≤ 1/8)
    (hε : 0 < ε) (hε' : ε ≤ α^2/64)
    (hJ : 0 < (J : ℝ)⁻¹) (hJ' : (J : ℝ)⁻¹ ≤ α^2/2048)
    (he' : e ≤ ε*(J : ℝ)⁻¹/100) :
    4*ε + 9*e + 2*(J : ℝ)⁻¹ < α/2 ∧
    4*ε + 6*e + 2*(J : ℝ)⁻¹ < 7*α^2/16 ∧ 3*e < (J : ℝ)⁻¹ := by
  have hs : α^2 ≤ α := by
    rw [sq]
    exact mul_le_of_le_one_right ha.le (by linarith only [ha'])
  have hh : (J : ℝ)⁻¹ ≤ 1 := by linarith only [hJ',hs,ha']
  have hv : ε ≤ 1 := by linarith only [hε',hs,ha']
  have he₁ := mul_le_mul_of_nonneg_left hh hε.le
  have he₂ := mul_le_mul_of_nonneg_right hv hJ.le
  refine ⟨?_, ?_, ?_⟩
  · linarith only [he₁,he',ha,hs,hε',hJ']
  · linarith only [he₁,he',sq_pos_of_pos ha,hε',hJ']
  · linarith only [he₂,he',hJ]

/-- The first threshold crossing lies strictly inside the grid.
All three losses have a common margin even at that crossing. -/
theorem Profile.stop (h : Profile α e Q D) (ha : 0 < α) (ha' : α ≤ 1/8)
    (hε : 0 < ε) (hε' : ε ≤ α^2/64)
    (hJ : 0 < (J : ℝ)⁻¹) (hJ' : (J : ℝ)⁻¹ ≤ α^2/2048)
    (he : 0 ≤ e) (he' : e ≤ ε*(J : ℝ)⁻¹/100) :
    ∃ f, Stop α e ε Q D J f := by
  classical
  obtain ⟨hb,hg,hh⟩ := budget ha ha' hε hε' hJ hJ' he'
  obtain ⟨hstart,hd,hend,hr⟩ := endpoint h hε he hb hJ
  have hεα : ε ≤ α := by linarith only [hb,he,hJ,hε]
  have hex : ∃ j, d D ε + ε ≤ k Q D ε (x J j) := ⟨J,hend⟩
  let f := Nat.find hex
  have hit : d D ε + ε ≤ k Q D ε (x J f) := Nat.find_spec hex
  have hle : f ≤ J := Nat.find_min' hex hend
  have hpos : 1 ≤ f := by
    by_contra! hf
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hf),x_zero,h.k_zero] at hit
    exact hstart.not_ge hit
  have first (j : ℕ) (hj : j < f) : k Q D ε (x J j) < d D ε + ε :=
    lt_of_not_ge (Nat.find_min hex hj)
  have gain (j : ℕ) (hj : j < f) :
      0 < k Q D ε (x J (j+1)) - k Q D ε (x J j) ∧
      k Q D ε (x J (j+1)) - k Q D ε (x J j) ≤ 2*(J : ℝ)⁻¹ + 4*e := by
    have hu := (x_le (show j+1 ≤ J from (Nat.succ_le_of_lt hj).trans hle) J).trans_eq (x_last hJ)
    have hm := h.increment ha hε hεα (x_nonneg J j) (x_le (Nat.le_succ j) J) hu
    rw [x_step] at hm
    exact ⟨(sub_pos.mpr hh).trans_le hm.1, hm.2.trans (by linarith only [he])⟩
  have hi (j : ℕ) (hj : j ≤ f) : k Q D ε (x J j) ≤ d D ε + ε + 2*(J : ℝ)⁻¹ + 4*e := by
    rcases hj.eq_or_lt with rfl | hlt
    · have hprev := Nat.sub_lt hpos Nat.one_pos
      have ht := (gain (f-1) hprev).2
      rw [Nat.sub_add_cancel hpos] at ht
      linarith only [first (f-1) hprev, ht]
    linarith only [first j hlt,hJ,he]
  have room := hr f hle (hi f le_rfl)
  have hm (j : ℕ) (hj : j ≤ f) := h.dominates hε hεα he'
    ((x_le (hj.trans hle) J).trans_eq (x_last hJ))
  refine ⟨f, ⟨hpos,hle,hit,first,room,hd,gain,hm,?_⟩⟩
  intro j hj
  have ht := middle h ha hε (x_nonneg J j) ((x_le hj J).trans room)
  unfold η
  refine ⟨?_,?_,?_⟩
  · linarith only [ht,hi j hj,hg]
  · linarith only [ht,hg,he,hJ,hε]
  · linarith only [ht,hm j hj,hg,he,hJ,hε]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power
end
