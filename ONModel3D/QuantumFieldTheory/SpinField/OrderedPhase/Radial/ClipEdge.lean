module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Order
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Monotone

/-! The two edge comparisons and their clipped longitudinal parts in
embedding/association/longitudinal.md, lines 48–64. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory Critical.AxialComparison
open scoped unitInterval

variable {N : ℕ+} {i j : Fin N} {A : Finset (Fin N)} {V E : Type}
variable [Fintype V] [Fintype E] {D : Split A i j} {S : Graph V E}
    {ν : Measure (V → Spin N)} {w : (V → Spin N) → ℝ} {c : ℝ}

private theorem Density.plus_edge (h : Density D S ν w c) (u v a : V) {f : ℝ → ℝ}
    (hf : Continuous f) (hn : ∀ z : V → I, 0 ≤ f (z u).val)
    (hm : ∀ {m : (V → I) → ℝ}, Monotone m → (∀ z, m z ∈ Set.Icc (0 : ℝ) 1) →
      Monotone (fun z => (z u).val + f (z u).val * m z)) :
    Positive ν w (fun η => proj A (η u) (η u) + f (proj A (η u) (η u)) * proj A (η u) (η v))
      (fun η => (η a).val i) := by
  have hp := D.P.good S.x S.y S.hJ S.hh
  have hmono := hm (monotone_word u v (hp.mono (.edge u v)) (hp.mem (.edge u v)))
    (word_mem u v (hp.mem (.edge u v)))
  have ha := h.positive_left
    (H := fun s => left u u s + f (left u u s) * left u v s)
    (r := fun z => (z u).val) (t := fun z => f (z u).val * (radius z u * radius z v))
    ((continuous_left u u).add ((hf.comp (continuous_left u u)).mul (continuous_left u v)))
    (.edge u v) (fun z b d => by simp only [left_diagonal, left_sample, mul_assoc])
    (fun z => mul_nonneg (hn z) (radius_pair_mem u v z).1)
    (by simpa only [mul_assoc] using hmono) a
  simpa only [left, Function.comp_apply, D.left] using ha

theorem Density.upper (h : Density D S ν w c) (u v a : V) :
    Positive ν w (fun η => proj A (η u) (η u) +
      (1 - proj A (η u) (η u)) * proj A (η u) (η v)) (fun η => (η a).val i) :=
  h.plus_edge u v a (f := fun r => 1 - r) (continuous_const.sub continuous_id)
    (fun z => sub_nonneg.mpr (z u).property.2) (fun hm hb => monotone_plus u hm hb)

theorem Density.lower (h : Density D S ν w c) (u v a : V) :
    Positive ν w (fun η => proj A (η u) (η u) -
      proj A (η u) (η u) * proj Aᶜ (η u) (η v)) (fun η => (η a).val i) := by
  have hq := D.Q.good S.x S.y S.hK S.hg
  have hm := monotone_word u v (hq.mono (.edge u v)) (hq.mem (.edge u v))
  have hmono := monotone_minus u (hm.comp_antitone antitone_otherBlock)
    (fun z => word_mem u v (hq.mem (.edge u v)) (otherBlock z))
  have ha := h.positive_right
    (H := fun s => left u u s - left u u s * right u v s)
    (r := fun z => (z u).val)
    (t := fun z => -(z u).val * (radius (otherBlock z) u * radius (otherBlock z) v))
    ((continuous_left u u).sub ((continuous_left u u).mul (continuous_right u v)))
    (.edge u v) (fun z b d => by
      simp only [left_diagonal, right_sample, mul_assoc, neg_mul, sub_eq_add_neg])
    (by simpa only [Function.comp_apply, mul_assoc, neg_mul, sub_eq_add_neg] using hmono) a
  simpa only [left, right, Function.comp_apply, D.left, D.right] using ha

theorem Density.lowClip (h : Density D S ν w c) (u v a : V) {ε : ℝ} (hε : 0 < ε) :
    Positive ν w (fun η => proj A (η u) (η u) +
      ε * (min 1 ((1 - proj A (η u) (η u)) / ε) * proj A (η u) (η v)))
      (fun η => (η a).val i) := by
  simpa only [mul_assoc] using h.plus_edge u v a (f := fun r => ε * min 1 ((1 - r) / ε))
    (continuous_const.mul (continuous_const.min ((continuous_const.sub continuous_id).div_const ε)))
    (fun z => mul_nonneg hε.le (clip_nonneg u hε (otherBlock z)))
    (fun hm hb => monotone_low u hm hb hε)

theorem Density.highClip (h : Density D S ν w c) (u v a : V) {ε : ℝ} (hε : 0 < ε) :
    Positive ν w (fun η => proj A (η u) (η u) +
      (1 - proj A (η u) (η u)) * proj A (η u) (η v) -
      ε * (min 1 ((1 - proj A (η u) (η u)) / ε) * proj A (η u) (η v)))
      (fun η => (η a).val i) := by
  simpa only [sub_mul, mul_assoc, add_sub_assoc] using h.plus_edge u v a
    (f := fun r => (1 - r) - ε * min 1 ((1 - r) / ε))
    ((continuous_const.sub continuous_id).sub (continuous_const.mul
      (continuous_const.min ((continuous_const.sub continuous_id).div_const ε))))
    (fun z => remainder_nonneg u hε (otherBlock z))
    (fun hm hb => monotone_high u hm hb hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
