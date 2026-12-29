module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Space
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The shell leaning inwards over the rectangle

At positive times take the sites where the time plus the signed
distance to the rectangle is within one of half the gap. This sum
changes by at most one along a bond, so together with the read sites
of the plane the shell separates the rectangle from the outside. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Square

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy.Sweep
open Plane (place layer)

variable {p q : QFTModel.ONModel3D.Site} {n : ℕ} {d : ℝ} {Z A B : Finset UniqueCFT.Entropy.Sweep.Site}

theorem position_step (ω : Circle × ℂ) (h : Adjacent p q) :
    |((q 0 : ℝ) - p 0)| + ‖position ω (below q) - position ω (below p)‖ ≤ 1 := by
  rw [position_sub]
  have he (i : Fin 3) (a b : QFTModel.ONModel3D.Site) (hb : b = a + Pi.single i 1) :
      |((b 0 : ℝ) - a 0)| + (|((b 1 : ℝ) - a 1)| + |((b 2 : ℝ) - a 2)|) = 1 := by
    subst hb
    fin_cases i <;> simp
  obtain ⟨i, h | h⟩ := h
  · refine le_trans (add_le_add le_rfl (embed_le _)) ?_
    simpa [below] using (he i p q h).le
  · refine le_trans (add_le_add le_rfl (embed_le _)) ?_
    have h' := (he i q p h).le
    rw [abs_sub_comm (p 0 : ℝ), abs_sub_comm (p 1 : ℝ), abs_sub_comm (p 2 : ℝ)] at h'
    simpa [below] using h'

namespace Frame

variable (F : Frame)

open Classical in
/-- The shell inside the cube, for a gap of width d. -/
def shell (n : ℕ) (d : ℝ) : Finset QFTModel.ONModel3D.Site :=
  {p ∈ box n | 1 ≤ p 0 ∧ |(p 0 : ℝ) + F.v p - d / 2| ≤ 1}

theorem mem_shell : p ∈ F.shell n d ↔ p ∈ box n ∧ 1 ≤ p 0 ∧ |(p 0 : ℝ) + F.v p - d / 2| ≤ 1 := by
  simp [shell]

/-- The time plus the signed distance changes by at most one along a bond. -/
theorem climb (h : Adjacent p q) : (q 0 : ℝ) + F.v q ≤ p 0 + F.v p + 1 := by
  have h₁ := position_step F.ω h
  have h₂ := (abs_le.mp (F.v_sub q p)).2
  have h₃ := le_abs_self ((q 0 : ℝ) - p 0)
  linarith

/-- The read sites of the plane and the shell cut the upper half of the
cube between the rectangle and the points beyond the gap. -/
theorem cut (hd : 2 < d) (hz : Disjoint Z A) (hz' : Disjoint Z B) (hab : Disjoint A B)
    (hu : Z ∪ A ∪ B = layer n) (ha : ∀ i ∈ A, F.u i ≤ 0) (hb : ∀ i ∈ B, d < F.u i) :
    Cut n Z A B (F.shell n d) := by
  refine ⟨hz, hz', hab, hu, fun p hp => (F.mem_shell.mp hp).1,
    fun p hp => (F.mem_shell.mp hp).2.1, fun a haA b hbB hr => ?_⟩
  have hside (p : QFTModel.ONModel3D.Site) (hp : p ∈ box n) (h0 : 0 ≤ p 0)
      (hs : p ∉ flat Z ∪ F.shell n d) : 1 < |(p 0 : ℝ) + F.v p - d / 2| := by
    rw [Finset.mem_union, not_or] at hs
    rcases h0.eq_or_lt with h | h
    · have hl : below p ∈ layer n := by
        have hb := Fintype.mem_piFinset.mp hp
        refine Fintype.mem_piFinset.mpr fun k => ?_
        fin_cases k
        · exact hb 1
        · exact hb 2
      have hp' : place (below p) = p := by
        funext k
        fin_cases k
        · exact h
        · rfl
        · rfl
      rw [← h, Int.cast_zero, zero_add, v]
      rw [← hu, Finset.mem_union, Finset.mem_union] at hl
      rcases hl with (hl | hl) | hl
      · exact (hs.1 (Finset.mem_image.mpr ⟨_, hl, hp'⟩)).elim
      · have := ha _ hl
        rw [abs_of_neg (by linarith)]
        linarith
      · have := hb _ hl
        rw [abs_of_pos (by linarith)]
        linarith
    · by_contra hc
      exact hs.2 (F.mem_shell.mpr ⟨hp, h, not_lt.mp hc⟩)
  have hlow : ∀ q, Relation.ReflTransGen (Step n (flat Z ∪ F.shell n d)) (place a) q →
      (q 0 : ℝ) + F.v q < d / 2 - 1 := by
    intro q hq
    induction hq with
    | refl =>
      rw [place_height, v_place, Int.cast_zero]
      linarith [ha a haA]
    | @tail b c _ hs ih =>
      have h₁ := F.climb hs.2.2
      have h₂ := hside c hs.2.1.1 hs.2.1.2.1 hs.2.1.2.2
      rcases lt_abs.mp h₂ with h | h <;> linarith
  have h := hlow _ hr
  rw [place_height, v_place, Int.cast_zero] at h
  linarith [hb b hbB]

/-- The plane and the shell lie on two sheets of slope at most one. -/
theorem covered (d : ℝ) {J : Finset QFTModel.ONModel3D.Site}
    (h : ∀ p ∈ J, p 0 = 0 ∨ |(p 0 : ℝ) + F.v p - d / 2| ≤ 1) : Sheet.Covered 2 1 J := by
  let f (a b : ℝ) : ℝ :=
    d / 2 - level F.x F.y F.l F.t (rotation F.ω.1 ((a + b * Complex.I) + F.ω.2))
  have hf : ∀ a b a' b', |f a b - f a' b'| ≤ 1 * (|a - a'| + |b - b'|) := by
    intro a b a' b'
    rw [one_mul]
    unfold f
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    refine (level_lipschitz _ _ _ _ _ _).trans ?_
    rw [← map_sub, LinearIsometryEquiv.norm_map, add_sub_add_right_eq_sub]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_eq ?_
    simp
  have h0 : ∀ a b a' b' : ℝ, |(fun _ _ => (0:ℝ)) a b - (fun _ _ => (0:ℝ)) a' b'| ≤
      1 * (|a - a'| + |b - b'|) := by
    intro a b a' b'
    simp only [sub_self, abs_zero, one_mul]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨![Sheet.Graph.upright _ h0, Sheet.Graph.upright f hf], fun p hp => ?_⟩
  rcases h p hp with h | h
  · refine ⟨0, Sheet.Graph.near_upright.mpr ?_⟩
    simp [h]
  · refine ⟨1, Sheet.Graph.near_upright.mpr ?_⟩
    have hv : f (p 1) (p 2) = d / 2 - F.v p := rfl
    rw [hv]
    convert h using 2
    ring

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Square
end
