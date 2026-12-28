module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Divide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Estimate

/-! # Reflection and the cost of reinserting the middle pair -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular

open Filter Set
open scoped Topology

open QFTInfra.Foundation
open Grid (Law)
open Shear (projection Gap Regular gamma)
open Real (exp)
open scoped InnerProductSpace ComplexConjugate CStarAlgebra

variable {ν : Law} {R A B N γ η b : ℝ} {t j k : Fin 3} {n : ℕ}

open NonGaussian (betaChi)

variable {a c u v : Letter} {d : ℕ} {s L U : ℝ} {P : Frames ν R A} {p q : List Letter}

private theorem first (hN : 2000 ≤ N) (h : t ≠ j)
    (hs : |s| = b) (he : 0 < η) (hu : η ≤ 1)
    (hl : 0 ≤ L) (hc : Cost (signal P) N 2 b U)
    (hn : p.length = 2) (hp : Ordered t j (gamma N) η p) :
    weight 1 η * ‖(P t j h).reading s p‖ ≤ exp ((L+U+10000*N^2)/2) := by
  cases p with
  | nil => simp at hn
  | cons c q =>
    let a : Letter := (c.1, fun _ => c.2 t - gamma N * η)
    have ha : gamma N * η ≤ c.2 t - a.2 t := by
      change gamma N * η ≤ c.2 t - (c.2 t - gamma N * η)
      rw [sub_sub_cancel]
    have hh := hc.right hN (by push_cast; linarith only [hN]) h hs he hu hn hp ha
    rw [weight]
    exact (mul_le_mul_of_nonneg_left ((P t j h).norm_first s q a c)
      (by positivity : 0 ≤ η^(32*1))).trans (hh.trans
        (Real.exp_le_exp.mpr (by linarith only [hl, sq_nonneg N])))

private theorem higher (hN : 2000 ≤ N) (hd : 2 ≤ d) (hn : (d:ℝ)+1 ≤ N)
    (h : t ≠ j) (hs : |s| = b) (he : 0 < η) (hu : η ≤ 1)
    (hl : Cost (signal P) N (d-1) b L) (hc : Cost (signal P) N (d+1) b U)
    (hm : p.length = 2*d) (hp : Ordered t j (gamma N) η p) :
    weight d η * ‖(P t j h).reading s p‖ ≤ exp ((L+U+10000*N^2)/2) := by
  obtain ⟨r, a, c, q, rfl, hr, hq⟩ := split_two (p := p) (m := d-2) (n := d) (by omega)
  obtain ⟨h₁, hac, h₂⟩ := order_two hp
  have hg := hac.gap (margin_pos hN).le
  have hd₁ : ((d-1 : ℕ):ℝ) ≤ N :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (by linarith only [hn])
  have hd₂ : ((d+1 : ℕ):ℝ) ≤ N := by simpa using hn
  have h₃ := hl.left hN hd₁ h hs he hu (by omega) h₁ hg
  have h₄ := hc.right hN hd₂ h hs he hu (by omega) h₂ hg
  rw [weight]
  refine (mul_le_mul_of_nonneg_left ((P t j h).norm_middle s r q a c)
    (by positivity : 0 ≤ η^(32*d))).trans ?_
  rw [show 32*d = 16*(d-1)+16*(d+1) by omega, pow_add, mul_mul_mul_comm]
  refine (mul_le_mul h₃ h₄ (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [sq_nonneg N]

theorem middle (P : Frames ν R A) (hN : 2000 ≤ N)
    (hd : 1 ≤ d) (hn : (d:ℝ)+1 ≤ N) (hL : 0 ≤ L)
    (hl : Cost (signal P) N (d-1) b L) (hc : Cost (signal P) N (d+1) b U) :
    Cost (signal P) N d b ((L+U+10000*N^2)/2) := by
  intro t j l x s η hs hx
  rw [norm_weighted P hx.axis l x s hx.pos]
  have hp := ordered_of_gap hx.gap hx.regular (margin_pos hN) hx.pos l
  have hm := length_ordered t l x
  rcases eq_or_lt_of_le hd with h | h
  · subst d
    exact first hN hx.axis hs hx.pos hx.unit hL hc hm hp
  exact higher hN h hn hx.axis hs hx.pos hx.unit hl hc hm hp

private theorem gap_half (h : Ahead t j γ η a c) (hg : 0 ≤ γ) (k : Fin 3) (s : ℝ) :
    Cone.Gap (γ/2) (η/2) (s * Complex.I) (((c.2 t - a.2 t : ℝ) : ℂ) / 2)
      (((c.2 j - a.2 j : ℝ) : ℂ) / 2) (((c.2 k - a.2 k : ℝ) : ℂ) / 2) := by
  apply vertical_gap
  · simp; linarith only [h.time]
  · simp
  · simp
  simp
  linarith only [h.time, h.gap hg]

private theorem gap_full (h : Ahead t j γ η a c) (hg : 0 ≤ γ) (k : Fin 3) (s : ℝ) :
    Cone.Gap (γ/2) (η/2) (s * Complex.I) (embed c.2 t - embed a.2 t)
      (embed c.2 j - embed a.2 j) (embed c.2 k - embed a.2 k) := by
  apply vertical_gap
  · simpa [embed] using sub_nonneg.mpr h.time.le
  · simp [embed]
  · simp [embed]
  simp only [embed, Complex.sub_re, Complex.ofReal_re]
  linarith only [h.time, h.gap hg]

theorem Frame.cost_clip (F : Frame ν R A t j) (hν : IsFreeBoundaryState betaChi ν)
    (hN : 2000 ≤ N) (hR : exp (N^200) ≤ R) (hA : 0 < A) (ha : A ≤ N)
    (hb : |s| ≤ N^16) (hη : cutoff R ≤ η) (hu : η ≤ 1)
    (h₁ : Ahead t j (gamma N) η a u) (h₂ : Ahead t j (gamma N) η u v)
    (h₃ : Ahead t j (gamma N) η v c) :
    η^32 * ‖F.clip s a u v c‖ ≤ exp (482*N + 3*|s|) := by
  have hh := (Seam.coordinate_range hN hR hη hu).2 (s * Complex.I) (by
    simpa using (show |s| ≤ 4*N^16 by linarith only [hb, abs_nonneg s]))
  have hg := (margin_pos hN).le
  have hc : ‖F.clip s a u v c‖ ≤ Cone.leg A (gamma N/2) (η/2) s ^ 2 := by
    have he := F.magnetic.pair_le
      hν hA hh u.1 v.1 (gap_half h₁ hg F.third s)
        (gap_full h₂ hg F.third s) (gap_half h₃ hg F.third s)
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_one, mul_zero, add_zero] at he
    exact he
  have he := (cutoff_pos ((Real.exp_pos _).trans_le hR)).trans_le hη
  exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ η^32)).trans
    ((leg_power hN hA ha he hu s 2).trans_eq (by push_cast; congr 1; ring))

private theorem step_long (hν : IsFreeBoundaryState betaChi ν)
    (hN : 2000 ≤ N) (hR : exp (N^200) ≤ R) (hA : 0 < A) (ha : A ≤ N)
    (hd : 2 ≤ d) (hn : (d:ℝ) ≤ N) (h : t ≠ j)
    (hs : |s| = b) (hb : b ≤ N^16) (hη : cutoff R ≤ η) (hu : η ≤ 1)
    (hl : Cost (signal P) N (d-1) b L)
    (hm : p.length = 2*d) (hp : Ordered t j (gamma N) η p) :
    weight d η * ‖(P t j h).reading s p‖ ≤ exp (L + 3*b + 10000*N^2) := by
  obtain ⟨r, a, u, v, c, q, rfl, hr, hq⟩ :=
    split_four (p := p) (m := d-2) (n := d-2) (by omega)
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := order_four hp
  have hd₁ : ((d-1 : ℕ):ℝ) ≤ N := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hn
  have he := (cutoff_pos ((Real.exp_pos _).trans_le hR)).trans_le hη
  have hg := (margin_pos hN).le
  have h₆ := hl.left hN hd₁ h hs he hu (by omega) h₁ (h₂.gap hg)
  have h₇ := hl.right hN hd₁ h hs he hu (by omega) h₅ (h₄.gap hg)
  have h₈ := (P t j h).cost_clip hν hN hR hA ha (hs.trans_le hb) hη hu h₂ h₃ h₄
  rw [weight]
  refine (mul_le_mul_of_nonneg_left ((P t j h).norm_step s r q a u v c)
    (by positivity : 0 ≤ η^(32*d))).trans ?_
  rw [show 32*d = 16*(d-1)+(32+16*(d-1)) by omega, pow_add, pow_add, mul_mul_mul_comm,
    mul_mul_mul_comm (η^32)]
  refine (mul_le_mul h₆ (mul_le_mul h₈ h₇ (by positivity) (Real.exp_pos _).le)
      (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hs]
  have hn' : 1 ≤ N := by linarith only [hN]
  linarith only [le_self_pow₀ hn' (by decide : (2:ℕ) ≠ 0), sq_nonneg N]

theorem step (P : Frames ν R A) (hν : IsFreeBoundaryState betaChi ν)
    (hN : 2000 ≤ N) (hR : exp (N^200) ≤ R) (hA : 0 < A) (ha : A ≤ N)
    (hd : 1 ≤ d) (hn : (d:ℝ) ≤ N) (hb : b ∈ Icc 0 (N^16)) (hL : 0 ≤ L)
    (hl : Cost (signal P) N (d-1) b L) :
    Cost (signal P) N d b (L+3*b+10000*N^2) := by
  intro t j l x s η hs hx
  rcases eq_or_lt_of_le hd with h | h
  · subst d
    refine (signal_le P hν hN hR hA ha (hs.trans_le hb.2) l hx).trans
      (Real.exp_le_exp.mpr ?_)
    push_cast
    rw [hs]
    have hn' : 1 ≤ N := by linarith only [hN]
    linarith only [hL, le_self_pow₀ hn' (by decide : (2:ℕ) ≠ 0), sq_nonneg N]
  rcases le_total η (2 * cutoff R) with ht | ht
  · exact (thin_signal P hν hN hR (hs.trans_le hb.2) l hx ht).trans
      (Real.one_le_exp_iff.mpr (by have := hb.1; positivity))
  have he := (cutoff_pos ((Real.exp_pos _).trans_le hR))
  rw [norm_weighted P hx.axis l x s hx.pos]
  exact step_long hν hN hR hA ha h hn hx.axis hs hb.2
    (by linarith only [ht,he]) hx.unit hl (length_ordered t l x)
      (ordered_of_gap hx.gap hx.regular (margin_pos hN) hx.pos l)


theorem reflection (P : Frames ν R A) (hν : IsFreeBoundaryState betaChi ν)
    (hN : 2000 ≤ N) (hR : exp (N^200) ≤ R) (hA : 0 < A) (ha : A ≤ N) :
    Reflection (signal P) N 10000 := by
  constructor
  · intro s hs t j l x b η hb hx
    simpa only [Nat.mul_zero, Nat.cast_zero, zero_mul] using
      signal_le P hν hN hR hA ha (hb.trans_le hs.2) l hx
  · intro d hd t j l x b η hb hx
    refine (signal_le P hν hN hR hA ha (hb.trans_le (by positivity)) l hx).trans
      (Real.exp_le_exp.mpr ?_)
    rw [hb]
    push_cast
    have h := hA.trans_le ha
    linarith only [mul_le_mul_of_nonneg_right hd h.le, sq_nonneg N]
  · intro d hd hn b _ L U hL _ hl hu
    exact middle P hN hd hn hL hl hu
  intro d hd hn b hb L hL hl
  exact step P hν hN hR hA ha hd hn hb hL hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular
end
