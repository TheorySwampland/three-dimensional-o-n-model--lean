module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Row

/-! Nonuniform finite activation estimate (5) in
os/vector/activate.md, with the finite graph input exposed as
insertion and Ward inequalities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation


variable {α : Type} [DecidableEq α] {A S : Finset α} {x : α}

variable {T : Type} [Fintype T] {k : ℕ}
  {Z : Finset α → ℝ} {L : α → Finset α → ℝ} {s B θ h R D δ : ℝ}
  {a : α → Fin k → T} {K : T → T → Finset α → ℝ}

def interaction (a : α → Fin k → T) (K : T → T → Finset α → ℝ)
    (z x : α) (S : Finset α) : ℝ :=
  ∑ t, block a K (a z t) x S

def pressureRate (B D : ℝ) (k : ℕ) : ℝ := 2 * B * D * k^2

theorem pressureRate_nonneg (hB : 0 ≤ B) (hD : 0 ≤ D) (k : ℕ) :
    0 ≤ pressureRate B D k := by unfold pressureRate; positivity

omit [DecidableEq α] [Fintype T] in
theorem interaction_nonneg (a : α → Fin k → T) (z x : α) (S : Finset α)
    (hk : ∀ u v, 0 ≤ K u v S) : 0 ≤ interaction a K z x S :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hk _ _

omit [DecidableEq α] in
theorem interaction_sum (ha : ∀ t, Set.InjOn (fun x => a x t) (A : Set α))
    (z : α) (S : Finset α) (hk : ∀ u v, 0 ≤ K u v S) :
    ∑ x ∈ A, interaction a K z x S ≤ k * ∑ t, row K (a z t) S := by
  unfold interaction
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ => block_sum ha _ _ (hk _)

theorem WardBound.variation (hw : WardBound A a K h R)
    (ha : ∀ t, Set.InjOn (fun x => a x t) (A : Set α))
    (hk : ∀ u v, ∀ U ⊆ A, 0 ≤ K u v U)
    (hb : InsertionBound A Z B) (hz : ∀ U ⊆ A, 0 < Z U)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hD : 0 ≤ D) (hh : 0 < h)
    (hd : 0 < δ) (hc : δ ≤ activityRadius B R k)
    (hs : s ∈ Set.Icc (0:ℝ) (δ*h)) (hθ : θ ∈ Set.Icc (0:ℝ) 1) (z : α) :
    s * B * mix A Z s θ (fun U => ∑ x ∈ A, D * interaction a K z x U) ≤
      mass A Z s * (pressureRate B D k * δ) := by
  have he := hw.row_le ha hk hb hz hB hR hs.1 hθ (activityRadius_le hB hR hh.le hc hs.2)
  have hu (U) (hU : U ⊆ A) : ∑ x ∈ A, D * interaction a K z x U ≤
      D * (k * ∑ t, row K (a z t) U) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (interaction_sum ha z U fun u v => hk u v U hU) hD
  have hm := mix_mono hz hs.1 hθ hu
  rw [mix_const_mul,mix_const_mul,mix_sum (D := (Finset.univ : Finset (Fin k)))] at hm
  have hp : 0 ≤ mix A Z s θ (fun U => ∑ x ∈ A, D * interaction a K z x U) := by
    have hh := mix_mono hz hs.1 hθ (F := fun _ => 0)
      (G := fun U => ∑ x ∈ A, D * interaction a K z x U)
      (fun U hU => Finset.sum_nonneg fun x _ => mul_nonneg hD
        (interaction_nonneg a z x U fun u v => hk u v U hU))
    rwa [mix_const,mul_zero] at hh
  have hr : h * ∑ t, mix A Z s θ (row K (a z t)) ≤ k * (2 * mass A Z s) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ => he _).trans_eq (by
      rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul])
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hs.2 hB) hm hp (by positivity)).trans ?_
  unfold pressureRate
  linarith only [mul_le_mul_of_nonneg_left hr
    (by positivity : 0 ≤ δ * B * D * k)]

theorem WardBound.pressure (hw : WardBound A a K h R)
    (ha : ∀ t, Set.InjOn (fun x => a x t) (A : Set α))
    (hk : ∀ u v, ∀ U ⊆ A, 0 ≤ K u v U)
    (hb : InsertionBound A Z B) (hz : ∀ U ⊆ A, 0 < Z U) (h0 : Z ∅ = 1)
    (hL : ∀ x ∈ A, ∀ U ⊆ A, 0 ≤ L x U)
    (he : ∀ x ∈ A, ∀ U ⊆ A, x ∉ U → Z (insert x U) = Z U * L x U)
    (hu : ∀ z ∈ A, ∀ x ∈ A, ∀ U ⊆ A, x ∉ U →
      L z (insert x U) - L z U ≤ D * interaction a K z x U)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hD : 0 ≤ D) (hh : 0 < h)
    (hd : 0 < δ) (hc : δ ≤ activityRadius B R k) :
    mass A Z (δ*h) ≤ Real.exp (δ*h * (∑ z ∈ A, L z ∅) +
      pressureRate B D k * δ^2 * h * A.card) := by
  have hm (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) (δ*h)) (z : α) (hz' : z ∈ A) :
      mix A Z s 1 (L z) ≤ mass A Z s * (L z ∅ + pressureRate B D k * δ) := by
    rw [mul_add]
    exact hb.mix_le hz hB hs.1 (L z) (fun x U => D * interaction a K z x U)
      (fun x _ U hU => mul_nonneg hD (interaction_nonneg a z x U fun u v => hk u v U hU))
      (hu z hz') (fun θ hθ => hw.variation ha hk hb hz hB hR hD hh hd hc hs hθ z)
  exact (mass_le_exp hz h0 hL he (mul_pos hd hh) hm).trans_eq (by congr 1; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
