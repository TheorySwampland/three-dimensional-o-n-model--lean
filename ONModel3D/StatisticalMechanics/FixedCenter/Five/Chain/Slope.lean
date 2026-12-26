module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain.Chord
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Bound
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Derivative
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Definition

/-! The ordinary angular slope along an ordered segment is bounded by the
endpoint slopes and the one-site Lipschitz estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain

open Angular Set Transport

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J : E → ℝ} {C D s : ℝ} {x y w : V → ℝ}

def SlopeBound (u v : E → V) (J : E → ℝ) (C : ℝ) : Prop :=
  ∀ {w : V → ℝ}, w ∈ Icc 0 1 → ∀ (i : V) (s t : ℝ),
    s ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 →
      |slope u v J 0 (Function.update w i s) i - slope u v J 0 (Function.update w i t) i| ≤
        C * |s - t|

theorem SlopeBound.ordered (hl : SlopeBound u v J C) (h : Network u v J D)
    (hx : x ∈ Icc 0 1) (hy : 0 ≤ y) (he : y ≤ x) (i : V) :
    slope u v J 0 y i ≤ slope u v J 0 x i + C * (x i - y i) := by
  have hu : y ≤ Function.update x i (y i) := by
    intro j
    by_cases hj : j = i
    · simp [hj]
    · simpa [Function.update_of_ne hj] using he j
  have hm := slope_mono h hy hu (i := i) (by simp)
  have hp := hl hx i (y i) (x i) ⟨hy i, (he i).trans (hx.2 i)⟩ ⟨hx.1 i, hx.2 i⟩
  rw [Function.update_eq_self, abs_sub_comm (y i), abs_of_nonneg (sub_nonneg.mpr (he i))] at hp
  linarith only [hm, (le_abs_self _).trans hp]

omit [Fintype V] [DecidableEq V] in
theorem point_between (he : y ≤ x) (hs : s ∈ Icc 0 1) : point s (x, y) ∈ Icc y x := by
  have h (i : V) := sub_nonneg.mpr (he i)
  constructor
  · intro i
    change y i ≤ (1 - s) * x i + s * y i
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2) (h i)]
  · intro i
    change (1 - s) * x i + s * y i ≤ x i
    nlinarith only [mul_nonneg hs.1 (h i)]

theorem SlopeBound.oscillation (hl : SlopeBound u v J C) (h : Network u v J D) (hC : 0 ≤ C)
    (hx : x ∈ Icc 0 1) (hy : 0 ≤ y) {z : V → ℝ} (hw : w ∈ Icc y x) (hz : z ∈ Icc y x)
    (i : V) :
    slope u v J 0 w i - slope u v J 0 z i ≤
      |slope u v J 0 x i - slope u v J 0 y i| + 2 * C * (x i - y i) := by
  have he := hl.ordered h hx (hy.trans hw.1) hw.2 i
  have he' := hl.ordered h ⟨hy.trans hz.1, hz.2.trans hx.2⟩ hy hz.1 i
  linarith only [he, he', le_abs_self (slope u v J 0 x i - slope u v J 0 y i),
    mul_nonneg hC (sub_nonneg.mpr (hw.1 i)), mul_nonneg hC (sub_nonneg.mpr (hz.2 i))]

theorem SlopeBound.chord (hl : SlopeBound u v J C) (h : Network u v J D)
    (hC : 0 ≤ C) (hx : x ∈ Icc 0 1) (hy : 0 ≤ y)
    (he : y ≤ x) (hs : s ∈ Icc 0 1) :
    (1 - s) * F u v J 0 x + s * F u v J 0 y - F u v J 0 (point s (x, y)) ≤
      s * (1 - s) * ∑ i, (x i - y i) *
        (|slope u v J 0 x i - slope u v J 0 y i| + 2 * C * (x i - y i)) := by
  let W := fun r => point r (x, y)
  let f := fun r => F u v J 0 (W r)
  let g := fun r => ∑ i, slope u v J 0 (W r) i * (y - x) i
  have h0 : f 0 = F u v J 0 x := by simp [f, W, point]
  have h1 : f 1 = F u v J 0 y := by simp [f, W, point]
  rw [← h0, ← h1]
  apply Chain.chord (f := f) (g := g) hs
  · intro t ht
    refine deriv_path h 0 (x := W) (x' := y - x) ht
      (fun r hr => hy.trans (point_between he hr).1) ?_
    intro i
    have hd := (((hasDerivAt_id' t).const_sub 1).mul_const (x i)).add
      ((hasDerivAt_id' t).mul_const (y i))
    exact hd.hasDerivWithinAt.congr_deriv (by simp [sub_eq_neg_add])
  · intro t ht r hr
    unfold g
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := hl.oscillation h hC hx hy (point_between he hr) (point_between he ht) i
    rw [Pi.sub_apply]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr (he i)))
    unfold W
    ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain
