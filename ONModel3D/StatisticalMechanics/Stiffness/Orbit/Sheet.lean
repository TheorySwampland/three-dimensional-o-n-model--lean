module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Below

/-! The balayage of a divergence to the plane `x 0 = 0`, continuity/orbit-score.md,
section 4. For a vector test `u` on the left side the test `div u` has the same
Newton pairings with the right side as a test `k` close to the plane on the right.
Here the squared distance of the plane predictions is written as a Newton pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory QFTInfra.Foundation
open Joint (Compact grad dot div divLinear curl compact_div compact_grad newtonPair_div_grad
  newtonPair_nonneg newtonPair_sq_le newtonPair_div_le dot_self_nonneg exists_curl_add_grad)
open QuantumFieldTheory.SpinField.OrderedPhase (newtonPair newtonPair_symm newtonPair_add_left
  newtonPair_add_right newtonPair_smul_left newtonPair_smul_right)
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (axisDerivative)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped ContDiff Topology

variable {c ε : ℝ} {u : Fin 3 → RealTest}

/-- The balayage of a divergence to the right neighbourhood of the plane. -/
theorem exists_sheet (hu : Compact u) (hc : c < 0) (hl : ∀ i, IsBelow c (u i)) (hε : 0 < ε) :
    ∃ k : RealTest, HasCompactSupport (⇑k) ∧ (∃ d < 0, IsBelow d (mirrorTest k)) ∧
      newtonPair k k ≤ 2 * newtonPair (div u) (div u) + 2 ∧
        newtonPair (div u) (mirrorTest (div u)) - 2 * newtonPair (div u) k + newtonPair k k ≤ ε := by
  let f := div u
  have hf : HasCompactSupport (⇑f) := compact_div hu
  have hfl : IsBelow c f := IsBelow.div hl
  have hN : 0 ≤ newtonPair f f := newtonPair_nonneg hf
  let δ := min 1 (ε ^ 2 / (2 * newtonPair f f + 2))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨g, e, hg, he, hed, hfe, -⟩ := exists_potential hu (show 0 < δ / 16 by positivity)
  let o := g - mirrorTest g
  have ho : HasCompactSupport (⇑o) := hg.sub (compact_mirrorTest hg)
  have hoo : mirrorTest o = -o := by
    simp only [o, map_sub, mirrorTest_mirrorTest, neg_sub]
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hs⟩ := (hpos.and ((tendsto_grad_strip ho hoo).eventually
    (gt_mem_nhds (show 0 < δ / 4 by positivity)))).exists
  let s := cut (strip r) o
  let a := cut (below r) o
  let b := -mirrorTest a
  have ha : HasCompactSupport (⇑a) := compact_cut _ ho
  have hb : HasCompactSupport (⇑b) := (compact_mirrorTest ha).neg
  have hsc : HasCompactSupport (⇑s) := compact_cut _ ho
  have hal : IsBelow (-r) a := isBelow_cut hr ho
  have hbl : mirrorTest b = -a := by simp only [b, map_neg, mirrorTest_mirrorTest]
  have hab : a + b = o - s := by
    ext y
    have h1 : o (back y) = -o y := by
      rw [← mirrorTest_apply, hoo]
      rfl
    change a y + -(mirrorTest a y) = o y - s y
    rw [mirrorTest_apply, cut_apply (contDiff_below r) ho, cut_apply (contDiff_below r) ho,
      cut_apply (contDiff_strip r) ho, h1, back_zero, strip]
    ring
  let k := mirrorTest f + div (grad b)
  have hk : HasCompactSupport (⇑k) := (compact_mirrorTest hf).add (compact_div (compact_grad hb))
  let d := max c (-r)
  have hd : d < 0 := max_lt hc (neg_neg_of_pos hr)
  have hkd : IsBelow d (mirrorTest k) := by
    intro y hy
    have h1 : mirrorTest k = f - div (grad a) := by
      simp only [k, map_add, mirrorTest_mirrorTest, ← div_mirrorField, ← grad_mirrorTest, hbl]
      rw [show grad (-a) = -grad a from Joint.gradLinear.map_neg a,
        show div (-grad a) = -div (grad a) from divLinear.map_neg _, ← sub_eq_add_neg]
    have h2 := IsBelow.div (fun i => hal.axisDerivative i) y ((le_max_right _ _).trans_lt hy)
    have h3 := hfl y ((le_max_left _ _).trans_lt hy)
    rw [h1, sub_apply, h3, show div (grad a) y = 0 from h2, sub_zero]
  have e1 : newtonPair f k = newtonPair f (mirrorTest f) := by
    have h1 : ∫ y, b y * f y = 0 := by
      simp only [mul_comm (b _)]
      refine integral_disjoint hd (fun y hy => hfl y ((le_max_left _ _).trans_lt hy)) fun y hy => ?_
      rw [hbl, neg_apply, hal y ((le_max_right _ _).trans_lt hy), neg_zero]
    rw [newtonPair_add_right, newtonPair_symm f (div (grad b)), newtonPair_div_grad, h1]
    ring
  have e2 : newtonPair (div (grad a)) k = 0 := by
    rw [newtonPair_div_grad, integral_disjoint hd
      (fun y hy => hal y ((le_max_right _ _).trans_lt hy)) hkd, neg_zero]
  let q := k - f + div (grad a)
  let w := mirrorField e - e - grad s
  have hq : q = div w := by
    have h1 : mirrorTest f = div (grad (mirrorTest g)) + div (mirrorField e) := by
      change mirrorTest (div u) = _
      rw [hfe, map_add, ← div_mirrorField, ← div_mirrorField, grad_mirrorTest]
    have h2 : div (grad a) + div (grad b) =
        div (grad g) - div (grad (mirrorTest g)) - div (grad s) := by
      rw [← div_grad_add, hab, div_grad_sub, div_grad_sub]
    have h3 : f = div (grad g) + div e := hfe
    change mirrorTest f + div (grad b) - f + div (grad a) = _
    rw [div_sub, div_sub, show mirrorTest f + div (grad b) - f + div (grad a) =
      mirrorTest f - f + (div (grad a) + div (grad b)) by abel, h2, h1, h3]
    abel
  have hw : Compact w := fun i => ((compact_mirrorField he i).sub (he i)).sub (compact_grad hsc i)
  have hqc : HasCompactSupport (⇑q) := hq ▸ compact_div hw
  have hqq : newtonPair q q ≤ δ := by
    have n1 := dot_add_self_le (mirrorField e - e) (-grad s)
    have n2 := dot_add_self_le (mirrorField e) (-e)
    have n3 (v : Fin 3 → RealTest) : dot (-v) (-v) = dot v v := by
      rw [← neg_one_smul ℝ v, Joint.dot_smul_left, Joint.dot_smul_right]
      ring
    rw [← sub_eq_add_neg, n3] at n1 n2
    rw [dot_mirrorField] at n2
    have n4 : newtonPair q q ≤ dot w w := by
      rw [hq]
      exact newtonPair_div_le hw
    have n5 : dot (grad s) (grad s) < δ / 4 := hs
    change dot w w ≤ _ at n1
    linarith
  have e0 : newtonPair q k = newtonPair k k - newtonPair f k + 0 := by
    change newtonPair (k - f + div (grad a)) k = _
    rw [newtonPair_add_left, newtonPair_sub_left, e2]
  have e3 : newtonPair f (mirrorTest f) - 2 * newtonPair f k + newtonPair k k = newtonPair q k := by
    rw [e0, e1]
    ring
  have e4 : newtonPair k k = newtonPair (f + q) k := by
    rw [newtonPair_add_left f, e0]
    ring
  have hK := newtonPair_nonneg hk
  have e5 : newtonPair k k ≤ 2 * newtonPair f f + 2 := by
    have h1 := newtonPair_sq_le (f := f + q) (hf.add hqc) hk
    have h2 := newtonPair_add_self_le hf hqc
    have h3 : δ ≤ 1 := min_le_left _ _
    change newtonPair (f + q) k ^ 2 ≤ newtonPair (f + q) (f + q) * _ at h1
    rw [← e4, sq] at h1
    rcases hK.eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    · linarith [le_of_mul_le_mul_right h1 h0]
  refine ⟨k, hk, ⟨d, hd, hkd⟩, e5, ?_⟩
  change newtonPair f (mirrorTest f) - 2 * newtonPair f k + newtonPair k k ≤ ε
  rw [e3]
  refine le_of_sq_le_sq (((newtonPair_sq_le hqc hk).trans (mul_le_mul hqq e5 hK hδ.le)).trans ?_) hε.le
  exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
