module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Bound.Local
import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Result

/-! The two distinct marked copies in slice.md (4) and gap.md (8).
All four kernel entries cross between the same two neighborhoods.
The sum over the four orientations allows coinciding physical bonds. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path.Bound

open Finset

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D c M : ℝ} {A : Frame N V E D} {f : V → ℝ} {x y a b z w : V} {e d : E}

theorem tag_le (hf : 0 ≤ f) (hx : ∀ u ∈ near A x, A.m f u ≤ M)
    (hy : ∀ u ∈ near A y, A.m f u ≤ M) (ha : a ∈ near A x) (hb : b ∈ near A y)
    (hz : z ∈ near A x) (hw : w ∈ near A y) :
    tag A f a b z w ≤ 72 * M ^ 2 * localSum A f x y := by
  have hm := Probe.m_nonneg A hf
  have ht := Probe.T_nonneg A f
  have hM := (hm a).trans (hx a ha)
  have hs : A.T f a b + A.T f a w + A.T f z b + A.T f z w ≤ 4 * localSum A f x y := by
    linarith only [le_localSum f ha hb, le_localSum f ha hw, le_localSum f hz hb, le_localSum f hz hw]
  have hs' := add_nonneg (add_nonneg (add_nonneg (ht a b) (ht a w)) (ht z b)) (ht z w)
  refine (Mark.tagged A hf a b z w).2.trans ?_
  calc
    _ ≤ 9 / 2 * (M + M) * (M + M) * (4 * localSum A f x y) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (hx a ha) (hx z hz))
        (by norm_num)) (add_le_add (hy b hb) (hy w hw)) (add_nonneg (hm b) (hm w))
        (by positivity)) hs hs' (by positivity)
    _ = _ := by ring

theorem separated_le (hf : 0 ≤ f) (hx : ∀ u ∈ near A x, A.m f u ≤ M)
    (hy : ∀ u ∈ near A y, A.m f u ≤ M) (he : e ∈ incident A x) (hd : d ∈ incident A y)
    (l r : Bool) : separated A f (e, l) (d, r) ≤ 72 * D ^ 2 * M ^ 2 * localSum A f x y := by
  obtain ⟨ha, hz⟩ := oriented he l
  obtain ⟨hw, hb⟩ := oriented hd r
  have hJ : A.J e * A.J d ≤ D ^ 2 := by
    rw [sq]
    exact mul_le_mul (A.strength e) (A.strength d) (A.ferro d) A.nonneg
  have hs := localSum_nonneg A f x y
  unfold separated
  refine (mul_le_mul_of_nonneg_left (tag_le hf hx hy ha hb hz hw)
    (mul_nonneg (A.ferro e) (A.ferro d))).trans ?_
  exact (mul_le_mul_of_nonneg_right hJ (by positivity)).trans_eq (by ring)

theorem edgeCost_le (hf : 0 ≤ f) (hdiag : ∀ z, c ≤ A.T f z z) (hc : 0 < c)
    (hx : ∀ z ∈ near A x, A.m f z ≤ M) (hy : ∀ z ∈ near A y, A.m f z ≤ M)
    (he : e ∈ incident A x) (hd : d ∈ incident A y) :
    edgeCost A f e d ≤ (D / c + 288 * D ^ 2) * M ^ 2 * localSum A f x y := by
  classical
  rw [edgeCost, add_mul, add_mul]
  refine add_le_add ?_ ?_
  · split_ifs with h
    · subst d
      exact repeated hf hdiag hc hx he hd
    have hD := A.nonneg
    have hs := localSum_nonneg A f x y
    positivity
  have h := separated_le hf hx hy he hd
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  exact (add_le_add (add_le_add (h true true) (h true false))
    (add_le_add (h false true) (h false false))).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path.Bound
