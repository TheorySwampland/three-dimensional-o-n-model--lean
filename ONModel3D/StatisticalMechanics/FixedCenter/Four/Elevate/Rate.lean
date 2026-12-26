module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate.Local
import Mathlib.Tactic

/-! All strand rates are nondecreasing, and each active bond gains
at least the seventh inverse power of the cutoff. This is the gap
used by Fourier transport in oneaxis/branch.md, (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate

open MeasureTheory Finset
open Four.Normal (radial)
open scoped ENNReal

open Four.Stream (Graph Profile Positive Center Branch)

variable {N : ℕ+} {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {X : Finset V} {Y : Finset E} {s L : ℝ} {p : Profile N V E}

variable {e : E}

theorem central_gap (G : Graph N V E) (hs : 0 < s) (hL : 4 ≤ L) (X : Finset V)
    (p : Profile N V E) (he : e ∈ Y) (l o : Bool) :
    G.branchRate s p l (Leaf.c (e,o)) + L⁻¹ ^ 7 ≤
      G.branchRate s (change G s L X Y p) l (Leaf.c (e,o)) := by
  obtain ⟨hx, hx'⟩ := inv_cutoff hL
  have h7 : L⁻¹ ^ 7 ≤ L⁻¹ := by
    simpa only [pow_one] using
      pow_le_pow_of_le_one hx.le (show L⁻¹ ≤ 1 by linarith) (by decide : 1 ≤ 7)
  change p.2 ((e,o),l) / s + L⁻¹ ^ 7 ≤ (change G s L X Y p).2 ((e,o),l) / s
  simp only [tip, ite_eq_left he]
  refine (add_le_add_right h7 _).trans ?_
  rw [le_div_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne', mul_comm L⁻¹, ← div_eq_mul_inv]
  exact leaf_add s hL _

theorem terminal_reserve (G : Graph N V E) (hs : 0 < s) (hL : 4 ≤ L) (X : Finset V)
    (hp : Positive p) (hg : Good s L Y p) (he : e ∈ Y) (l o : Bool) :
    G.branchRate s p l (Leaf.k (e,o)) +
      ‖G.A (change G s L X Y p).1.1 (Leaf.corner G.u G.v (e,o)) l‖ * (L⁻¹ / 2) * L⁻¹ ≤
    G.branchRate s (change G s L X Y p) l (Leaf.k (e,o)) := by
  let i := ((e,o),l)
  let B := ‖G.A (change G s L X Y p).1.1 (Leaf.corner G.u G.v (e,o)) l‖
  let T := leaf (s / L) L⁻¹ (p.2 i)
  have hT := leaf_le hs hL (p.2 i)
  have hT' := leaf_floor hs hL (hp.2 i)
  have ha : 0 ≤ G.α p l (e,o) := mul_nonneg (norm_nonneg _) (hp.1 (e,l)).le
  have hb : 0 ≤ B * (L⁻¹ / 2) :=
    mul_nonneg (norm_nonneg _) (half_pos (inv_cutoff hL).1).le
  change G.α p l (e,o) * p.2 i + B * (L⁻¹ / 2) * L⁻¹ ≤
    G.α (change G s L X Y p) l (e,o) * (change G s L X Y p).2 i
  have heq : (change G s L X Y p).2 i = T := by simp only [tip, i, T, ite_eq_left he]
  rw [heq]
  refine (add_le_add (mul_le_mul_of_nonneg_left hT ha) (mul_le_mul_of_nonneg_left hT' hb)).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (α_reserve G hL X hp hg he l o) ((hp.2 i).le.trans hT)

theorem rate_mono (hs : 0 < s) (hL : 4 ≤ L) (hc : Covers G X Y)
    (hp : Positive p) (hg : Good s L Y p) (l : Bool) (a : Leaf.Bond E) :
    G.branchRate s p l a ≤ G.branchRate s (change G s L X Y p) l a := by
  obtain ⟨⟨e,o⟩,r⟩ := a
  by_cases he : e ∈ Y
  · have hx := (inv_cutoff hL).1
    cases r
    · exact (le_add_of_nonneg_right (by positivity : 0 ≤ L⁻¹ ^ 7)).trans
        (central_gap G hs hL X p he l o)
    refine le_trans ?_ (terminal_reserve G hs hL X hp hg he l o)
    exact le_add_of_nonneg_right (by positivity)
  exact (rate_eq s L hc p he l o r).symm.le

theorem rate_gap (hs : 0 < s) (hL : 4 ≤ L) (hc : Covers G X Y)
    (hp : Positive p) (hg : Good s L Y p) (l : Bool) {a : Leaf.Bond E} (ha : Active G X Y a) :
    G.branchRate s p l a + L⁻¹ ^ 7 ≤ G.branchRate s (change G s L X Y p) l a := by
  obtain ⟨⟨e,o⟩,r⟩ := a
  cases r
  · exact central_gap G hs hL X p ha.1 l o
  have hi : Leaf.corner G.u G.v (e,o) ∈ X := ha.2 rfl
  have he : e ∈ Y := by
    by_contra hn
    exact corner_outside hc hn o hi
  refine le_trans (add_le_add_right ?_ _) (terminal_reserve G hs hL X hp hg he l o)
  obtain ⟨hx, hx'⟩ := inv_cutoff hL
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (origin_le G s hL Y p hi l) (half_pos hx).le) hx.le)
  nlinarith only [mul_le_mul_of_nonneg_left (show L⁻¹ ≤ 1/2 by linarith)
    (pow_nonneg hx.le 6)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate
end
