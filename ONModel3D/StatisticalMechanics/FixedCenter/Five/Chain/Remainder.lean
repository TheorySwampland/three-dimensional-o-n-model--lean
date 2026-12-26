module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain.Base
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Interpolation

/-! The log density error for the two complementary planes on the same ordered
segment. Normalization of the ordinary table cancels exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain

open Set Split Angular Transport
open Real (log)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J t : E → ℝ} {D C τ s : ℝ} {x y d : V → ℝ}

/-- The upper bound for the oscillation of the derivative of the reference log density. -/
def remainder (u v : E → V) (J : E → ℝ) (d : V → ℝ) (C : ℝ)
    (x y : V → ℝ) : ℝ :=
  ∑ i, (x i - y i) * (|slope u v J 0 x i - slope u v J 0 y i| +
    |slope u v J 0 (d - y) i - slope u v J 0 (d - x) i| + 4 * C * (x i - y i))

theorem SlopeBound.remainder_le (hl : SlopeBound u v J C) (h : Network u v J D)
    (hC : 0 ≤ C) (hd : Box d) (hx : x ∈ Icc 0 d) (hy : y ∈ Icc 0 d)
    (he : y ≤ x) (hs : s ∈ Icc 0 1) :
    (1 - s) * log (density d (base u v J d) x) + s * log (density d (base u v J d) y) -
        log (density d (base u v J d) (point s (x, y))) ≤
      s * (1 - s) * remainder u v J d C x y := by
  have hxy := hl.chord h hC ⟨hx.1, hx.2.trans hd.small⟩ hy.1 he hs
  have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
  have hYX := hl.chord h hC
    ⟨sub_nonneg.mpr hy.2, (sub_le_self d hy.1).trans hd.small⟩
    (sub_nonneg.mpr hx.2) (sub_le_sub_left he d) hs'
  have hpoint : point (1 - s) (d - y, d - x) = d - point s (x, y) := by
    ext i
    simp only [point, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hpoint, sub_sub_cancel, mul_comm (1 - s) s] at hYX
  have hW : point s (x, y) ∈ Icc 0 d := point_mem ⟨hx, hy⟩ hs
  rw [log_base u v J hd hx, log_base u v J hd hy, log_base u v J hd hW,
    show ∀ a b c k : ℝ, (1 - s) * (a - k) + s * (b - k) - (c - k) =
      (1 - s) * a + s * b - c from fun _ _ _ _ => by ring]
  refine le_trans (le_of_eq ?_) ((add_le_add hxy hYX).trans_eq ?_)
  · ring
  · rw [← mul_add, ← Finset.sum_add_distrib]
    unfold remainder
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply]
    ring

theorem SlopeBound.log_le (hl : SlopeBound u v J C) (h : Network u v J D)
    (hC : 0 ≤ C) (hd : Box d) (hτ : τ ≤ 1) (ht : ∀ e, |t e| ≤ τ)
    (hx : x ∈ Icc 0 d) (hy : y ∈ Icc 0 d) (he : y ≤ x) (hs : s ∈ Icc 0 1) :
    (1 - s) * log (density d (plus u v J t d) x) +
        s * log (density d (minus u v J t d) y) -
        log (density d (base u v J d) (point s (x, y))) ≤
      D * τ ^ 2 * Fintype.card V + s * (1 - s) * remainder u v J d C x y := by
  have h₁ := mul_le_mul_of_nonneg_left (log_plus_le h hd hτ ht hx) (sub_nonneg.mpr hs.2)
  have h₂ := mul_le_mul_of_nonneg_left (log_minus_le h hd hτ ht hy) hs.1
  linarith only [h₁, h₂, hl.remainder_le h hC hd hx hy he hs]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain
