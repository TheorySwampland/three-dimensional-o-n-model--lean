module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Complement

/-! The complementary dot product has one or two equivalent coordinates.
Together with the conditional comparison this gives disorder/stiff (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark

open LeeYang MvPolynomial
open FixedCenter.Large.Projection
open QuantumFieldTheory.SpinField.OrderedPhase.Radial (proj)
open Stiffness.Slab (profile)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {f : V → ℝ}

omit [Fintype V] in
include A in
theorem frame_three : 3 ≤ N.val := by
  have h := Finset.card_le_univ ({A.i,A.j,A.k} : Finset (Fin N))
  simpa [A.ij, A.ik, A.jk] using h

omit [Fintype V] in
theorem empty_of_small (h4 : N.val ≤ 4) : A.w = 0 := by
  rcases A.background with h | ⟨_,_,_,_,_,h,_⟩
  · exact h
  · omega

theorem action_of_small (h4 : N.val ≤ 4) (f : V → ℝ) :
    A.action f = Stiffness.Slab.act A.i A.u A.v A.J f := by
  rw [Frame.action, empty_of_small A h4, zero_add, Stiffness.Slab.act_eq]

/-- Each axis complementary to the marked plane reads the same expectation. -/
theorem complement_coord (h4 : N.val ≤ 4) (f : V → ℝ) {c : Fin N} (hci : c ≠ A.i)
    {p : Poly V N} (hp : turn A.j c p = 0) (x y : V) :
    read A f (p * (X (x,c) * X (y,c))) =
      read A f (p * (X (x,A.j) * X (y,A.j))) := by
  by_cases h : A.j = c
  · rw [h]
  have hc (z : V) : (A.w + profile A.i f) z c = 0 := by
    simp [empty_of_small A h4, profile, hci]
  have ht := ward_free (u := A.u) (v := A.v) (J := A.J) h (Probe.free A f) hc
    (p * (X (x,A.j) * X (y,c)))
  have he : turn A.j c (p * (X (x,A.j) * X (y,c))) =
      p * (X (x,A.j) * X (y,A.j)) - p * (X (x,c) * X (y,c)) := by
    simp only [turn] at hp ⊢
    simp only [Derivation.leibniz, hp, rot_X_source h, rot_X_target, smul_eq_mul, map_one, one_mul]
    ring
  rw [he, map_sub, sub_eq_zero] at ht
  exact ht.symm

theorem complement_mean (h4 : N.val ≤ 4) (f : V → ℝ) {p : Poly V N}
    (hp : ∀ c, c ≠ A.i → c ≠ A.k → turn A.j c p = 0) (x y : V) :
    let B := ({A.i,A.k} : Finset (Fin N))ᶜ
    mean (A.action f) (fun σ => ev p σ * proj B (σ x) (σ y)) =
      B.card * read A f (p * (X (x,A.j) * X (y,A.j))) := by
  intro B
  have he (c : Fin N) (hc : c ∈ B) : read A f (p * (X (x,c) * X (y,c))) =
      read A f (p * (X (x,A.j) * X (y,A.j))) := by
    have h : c ≠ A.i ∧ c ≠ A.k := by simpa [B] using hc
    exact complement_coord A h4 f h.1 (hp _ h.1 h.2) _ _
  have hsum : read A f (∑ c ∈ B, p * (X (x,c) * X (y,c))) =
      B.card * read A f (p * (X (x,A.j) * X (y,A.j))) := by
    rw [map_sum, Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul]
  rw [← hsum, read_apply]
  exact congrArg _ (funext fun σ => by simp [proj, Finset.mul_sum])

/-- Negative correlation between the same-sign pair and the orthogonal pair. -/
theorem separated (h4 : N.val ≤ 4) (hf : 0 ≤ f) (a b x y : V) :
    read A f (pairing A.i A.k a b * (X (x,A.j) * X (y,A.j))) ≤
      read A f (pairing A.i A.k a b) * A.T f x y := by
  let B := ({A.i,A.k} : Finset (Fin N))ᶜ
  let p := pairing A.i A.k a b
  have hc : 0 < (B.card : ℝ) := by
    have h : A.j ∈ B := by simp [B, A.ij.symm, A.jk]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨A.j,h⟩)
  have hp (c : Fin N) (hi : c ≠ A.i) (hk : c ≠ A.k) : turn A.j c p = 0 := by
    simp [turn, p, pairing, Derivation.leibniz, rot_X_other hi.symm A.ij,
      rot_X_other hk.symm A.jk.symm]
  have he (σ : V → Spin N) : ev p σ =
      (σ a).val A.i * (σ b).val A.i - (σ a).val A.k * (σ b).val A.k := by
    simp [p, pairing]
  have h1 := complement_mean A h4 f hp x y
  have h2 := complement_mean A h4 f (p := 1) (fun _ _ _ => Derivation.map_one_eq_zero _) x y
  simp only [ev_one, one_mul, read_T] at h2
  have h := complement (u := A.u) (v := A.v) (frame_three A) h4 A.ik A.ferro hf a b x y
  simp only [← action_of_small A h4, ← he, h1, h2] at h
  rw [mul_left_comm _ (↑B.card : ℝ)] at h
  exact le_of_mul_le_mul_left h hc

/-- In dimensions three and four no enlargement of the four sites is needed. -/
theorem small (h4 : N.val ≤ 4) (hf : 0 ≤ f) (a b x y : V) :
    read A f (pairing A.i A.k a b * (X (x,A.j) * X (y,A.j))) ≤ A.m f a * A.m f b * A.T f x y :=
  (separated A h4 hf a b x y).trans
    (mul_le_mul_of_nonneg_right (pair_le A f a b) (Probe.T_nonneg A f x y))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark
end
