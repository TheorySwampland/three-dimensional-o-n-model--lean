module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Mass

/-! Average the Ward inequality only after the active indices have
been thinned. A given site occurs at most once per slot as the window
is translated. This proves the row estimate os/vector/activate.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation


variable {α : Type} [DecidableEq α] {A S : Finset α} {x : α}

variable {T : Type} [Fintype T] {k : ℕ}
  {Z : Finset α → ℝ} {s B θ h R : ℝ}
  {a : α → Fin k → T} {K : T → T → Finset α → ℝ}

def row (K : T → T → Finset α → ℝ) (u : T) (S : Finset α) : ℝ :=
  ∑ v, K u v S

def block (a : α → Fin k → T) (K : T → T → Finset α → ℝ)
    (u : T) (x : α) (S : Finset α) : ℝ :=
  ∑ t, K u (a x t) S

omit [DecidableEq α] in
theorem block_sum (ha : ∀ t, Set.InjOn (fun x => a x t) (A : Set α))
    (u : T) (S : Finset α) (hk : ∀ v, 0 ≤ K u v S) :
    ∑ x ∈ A, block a K u x S ≤ k * row K u S := by
  classical
  unfold block
  rw [Finset.sum_comm]
  have h (t : Fin k) : ∑ x ∈ A, K u (a x t) S ≤ row K u S := by
    rw [← Finset.sum_image (f := fun v => K u v S) (ha t)]
    exact Finset.sum_le_univ_sum_of_nonneg hk
  exact (Finset.sum_le_card_nsmul _ _ _ (fun t _ => h t)).trans_eq (by
    rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul])

def WardBound (A : Finset α) (a : α → Fin k → T) (K : T → T → Finset α → ℝ)
    (h R : ℝ) : Prop :=
  ∀ u, ∀ S ⊆ A, h * row K u S ≤ 1 + R * ∑ x ∈ S, block a K u x (S.erase x)

theorem WardBound.row_le (hw : WardBound A a K h R)
    (ha : ∀ t, Set.InjOn (fun x => a x t) (A : Set α))
    (hk : ∀ u v, ∀ U ⊆ A, 0 ≤ K u v U)
    (hb : InsertionBound A Z B) (hz : ∀ U ⊆ A, 0 < Z U)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hs : 0 ≤ s) (hθ : θ ∈ Set.Icc (0:ℝ) 1)
    (hc : R * (s * B * k) ≤ h/2) (u : T) :
    h * mix A Z s θ (row K u) ≤ 2 * mass A Z s := by
  have hpos (x : α) (_ : x ∈ A) (U : Finset α) (hu : U ⊆ A) :
      0 ≤ block a K u x U := Finset.sum_nonneg fun _ _ => hk _ _ U hu
  have h1 := mix_mono hz hs hθ (hw u)
  rw [mix_const_mul,mix_add,mix_const,mul_one,mix_const_mul] at h1
  have h2 := hb.retained hz hB hs hθ (block a K u) hpos
  have h3 := mix_mono hz hs hθ (fun U hU => block_sum ha u U (fun v => hk u v U hU))
  rw [mix_const_mul] at h3
  have hn : 0 ≤ mix A Z s θ (row K u) := by
    have hm := mix_mono hz hs hθ (F := fun _ => 0) (G := row K u)
      (fun U hU => Finset.sum_nonneg fun _ _ => hk _ _ U hU)
    rwa [mix_const,mul_zero] at hm
  have h4 := h2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h3 (mul_nonneg hs hB)) hθ.1)
  have h5 : R * mix A Z s θ (fun U => ∑ x ∈ U, block a K u x (U.erase x)) ≤
      h/2 * mix A Z s θ (row K u) := by
    refine (mul_le_mul_of_nonneg_left h4 hR).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hn)
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
      (mul_nonneg (mul_nonneg hs hB) (mul_nonneg (Nat.cast_nonneg _) hn)) hθ.2)
        hR).trans_eq (by ring)
  linarith only [h1,h5]

def activityRadius (B R : ℝ) (k : ℕ) : ℝ := (2 * (1 + R * B * k))⁻¹

theorem activityRadius_pos (hB : 0 ≤ B) (hR : 0 ≤ R) (k : ℕ) : 0 < activityRadius B R k :=
  inv_pos.mpr (by positivity)

theorem activityRadius_le {δ : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hh : 0 ≤ h)
    (hd : δ ≤ activityRadius B R k) (hs : s ≤ δ*h) :
    R * (s * B * k) ≤ h/2 := by
  have ht : s ≤ (2 * (1 + R * B * k))⁻¹ * h :=
    hs.trans (mul_le_mul_of_nonneg_right hd hh)
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)] at ht
  by_cases hp : 0 ≤ s
  · linarith only [ht,hp]
  · have hu := mul_nonpos_of_nonneg_of_nonpos hR (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) hB) (Nat.cast_nonneg k))
    exact hu.trans (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
