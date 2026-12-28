module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Pair

/-! Unite the exceptional marked words and pay the exceptional
portion of the reverse estimate only once per first position. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open NonGaussian Qualification
open IntegerCharge.Growth.History (State)
open scoped ENNReal Classical

/-- Total one-bridge marked mass of an outward excursion followed
by a return to the specified neighborhood. -/
@[expose] noncomputable def returns (ν : State) (V : Annulus) (N j : ℕ) (r H : ℝ) :=
  ∑ x ∈ region V j, (marked ν N j x).read (fun u => Nearby V j x u ∧ Return x r H u)

/-- Pointwise estimate on the reverse pairing. The error at the
first mark is shared by all choices of the second mark. -/
@[expose] def Reverse (ν : State) (V : Annulus) (N j : ℕ) (S L ε : ℝ) : Prop :=
  ∃ e : Site → ℝ, (∀ x, 0 ≤ e x) ∧ (∑ x ∈ region V j, e x) ≤ ε * clock ν j ∧
    ∀ x ∈ region V j, ∀ y ∈ region V j, dist y x < L/2 →
      coupled ν V N j S L x y ≤ ε * amplitude ν (2^j)^2 + e x * amplitude ν (2^j)

variable {ν : State} {V : Annulus} {N j s δ t : ℕ} {R L U ε : ℝ}

private theorem read_union (W : Table N) {P Q H : Leg N → Prop}
    (h : ∀ u, P u → Q u ∨ H u) : W.read P ≤ W.read Q + W.read H := by
  rw [Table.read,Table.read,Table.read,← ENNReal.toReal_add (W.raw_finite Q) (W.raw_finite H)]
  apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨W.raw_finite Q,W.raw_finite H⟩)
  unfold Table.raw
  rw [← tsum_add]
  refine tsum_le_tsum fun u => ?_
  split
  · rename_i hu
    rcases h u hu with he | he
    · rw [ite_eq_left he]; exact le_add_of_nonneg_right zero_le
    rw [ite_eq_left he]; exact le_add_of_nonneg_left zero_le
  exact zero_le

theorem exception_sum (ν : State) (V : Annulus) (N j t δ : ℕ) (R L : ℝ) :
    (∑ x ∈ region V j, exception ν V N j t δ R L x) ≤
      returns ν V N j (6*δ) (L/2) + returns ν V N j (R + 10*t) δ := by
  rw [returns,returns,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun _ _ => read_union _ ?_
  rintro u ⟨h,hu|hu⟩
  · exact .inl ⟨h,hu⟩
  exact .inr ⟨h,hu⟩

theorem price (hν : IsFreeBoundaryState betaChi ν) (hU : 0 ≤ U)
    (ho : Occupation ν V U N j) (ht : 20 * (t:ℝ) ≤ V.a * 2^j)
    (hj : 10*t ≤ 2^j) (hd : 10*t ≤ δ) (hs : 4*δ ≤ s) (hl : 4 * (δ:ℝ) < L)
    (ha : returns ν V N j (6*δ) (L/2) ≤ ε * clock ν j)
    (hb : returns ν V N j (R+10*t) δ ≤ ε * clock ν j)
    (hr : Reverse ν V N j ((s:ℝ)/4) L ε) :
    ∃ f : Site → ℝ, (∀ x, 0 ≤ f x) ∧ (∑ x ∈ region V j, f x) ≤
      (1+2*U) * ε * clock ν j ∧
      ∀ z ∈ centers V j, ∀ x ∈ around z (10*t), ∀ y ∈ around z (10*t),
        accepted ν V N j s δ R z x y ≤
          ε * amplitude ν (2^j)^2 + (f x + f y) * amplitude ν (2^j) := by
  obtain ⟨e,he,he',h⟩ := hr
  let a := exception ν V N j t δ R L
  have hp (x) : 0 ≤ a x := exception_nonneg ..
  refine ⟨fun x => e x + U * a x,fun x => add_nonneg (he x) (mul_nonneg hU (hp x)),?_,?_⟩
  · have hu : (∑ x ∈ region V j, a x) ≤ ε * clock ν j + ε * clock ν j :=
      (exception_sum ..).trans (add_le_add ha hb)
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    exact (add_le_add he' (mul_le_mul_of_nonneg_left hu hU)).trans_eq (by ring)
  intro z hz x hx y hy
  have hw : 10*(t:ℝ) ≤ δ := by exact_mod_cast hd
  have hxy : dist y x < L/2 := by
    linarith only [dist_triangle_right y x z,around_dist hx,around_dist hy,hw,hl]
  have hg := h x (region_cover V hz hj hx) y (region_cover V hz hj hy) hxy
  refine (pair_price ho ht hx hy hd hs hl R).trans ?_
  unfold a
  linarith only [hg,mul_nonneg (he y) (amplitude_pos hν (2^j)).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
