module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Definition
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate.Origin
import Mathlib.Tactic

/-! Keeping the center and the two noise coordinates bounded keeps the
moving radius away from zero throughout the support of the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Mesh Four.Stream
open Leaf (Side)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {K b s : ℝ} {q : Base N V E} {x : Space E}

namespace Bounded

theorem amp (hq : Bounded K q) (G : Graph N V E) (p : Bool) (i : Side E) :
    G.amp q p i ≤ K := by
  rw [Graph.amp, Graph.drift, norm_mul, Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Elevate.norm_A G _ _ _)).trans (hq _)

theorem close (hq : Bounded K q) (G : Graph N V E) (hb : 0 < b) (hK : b*K ≤ 1/8)
    (hs : s ∈ Ito.slab b) {r : ℝ} (hx : ∀ j, |x j| ≤ r) (p : Bool) (i : Side E) :
    |G.T q s x p i - 1| ≤ 1/8 + (r+r) := by
  have ht := (half_pos hb).trans_le hs.1
  have h₁ : ‖(s:ℂ) * G.drift q (i,p)‖ ≤ 1/8 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact (mul_le_mul hs.2 (hq.amp G p i) (norm_nonneg _) hb.le).trans hK
  have h₂ : ‖point x (i,p)‖ ≤ r+r :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (hx _) (hx _))
  unfold Graph.T Graph.Z
  conv_lhs => rw [add_assoc, ← norm_one (α := ℂ)]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [add_sub_cancel_left]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

theorem positive (hq : Bounded K q) (G : Graph N V E) (hb : 0 < b) (hK : b*K ≤ 1/8)
    (hs : s ∈ Ito.slab b) (hx : ∀ j, |x j| ≤ 1/4) (p : Bool) :
    Leaf.Pos (G.T q s x p) := by
  intro i
  linarith only [(abs_le.mp (hq.close G hb hK hs hx p i)).1]

theorem radius (hq : Bounded K q) (G : Graph N V E) (hb : 0 < b) (hK : b*K ≤ 1/8)
    (hs : s ∈ Ito.slab b) (hx : Small x) (p : Bool) (i : Side E) :
    G.T q s x p i ∈ Set.Icc (1/2:ℝ) 2 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hq.close G hb hK hs hx p i)
  constructor <;> linarith

end Bounded

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
