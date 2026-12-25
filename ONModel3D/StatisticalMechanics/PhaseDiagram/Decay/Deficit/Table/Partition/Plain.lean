module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Split

/-! The bound for the mean of the table corrected to the third order: the power one
third of the factorial, an exponential constant, and the factor of one marked slot taken once.
slow/stitch.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

open Finset
open Series
open Tensor (joint)
open _root_.QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric (layerAt OpBound)

variable {J V Ω : Type} [DecidableEq J] [Fintype V]

theorem third_mono {m n : ℕ} (h : m ≤ n) : third m ≤ third n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact (le_mul_of_one_le_right (third_nonneg m) (one_le_third k)).trans (third_mul m k)

theorem Grows.mass {K G : Family J V} {a a' : ℝ} {t : J → ℝ} {j : ℕ} (hK : Grows K.mass a t j)
    (hG : Grows G.mass a' t j) (ha : 0 ≤ a) (ha' : 0 ≤ a') (ht : ∀ i, 0 ≤ t i) :
    Grows (K.mul G).mass (a * a') (fun i => 2 * t i) j := fun A hA =>
  ⟨Family.mass_nonneg _ _, (Family.mass_mul K G A).trans (hK.mul hG ha ha' ht A hA).2⟩

theorem size_act_neg {I : Type} [Fintype I] [DecidableEq I] (M : I → V → V → ℝ)
    (T : (I → V) → ℝ) : size (act M fun x => -T x) = size (act M T) := by
  have : (act M fun x => -T x) = fun x => -act M T x := by
    ext x; simp only [act, mul_neg, sum_neg_distrib]
  rw [this]; simp only [size, neg_sq]

theorem _root_.QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric.OpBound.mono {I : Type} [Fintype I] [DecidableEq I]
    {k : I} {T : (I → V) → ℝ} {c d : ℝ} (h : OpBound k T c) (hc : c ≤ d) : OpBound k T d :=
  fun u t => (h u t).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

variable [DecidableEq V] {E E₀ : (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ} {H L : V → V → ℝ} {j : ℕ}
  {a b θ : ℝ}

/-- The exponential of one low order without the marked slot. -/
theorem Bounds.lay_plain : ∃ C ≥ (1:ℝ), ∀ {J V Ω : Type} [DecidableEq J] [Fintype V]
    [DecidableEq V] {E E₀ : (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ} {H L : V → V → ℝ} {j : ℕ} {a b θ : ℝ},
    Bounds E E₀ Q H L j a b θ → 0 ≤ b → ∀ r, 1 ≤ r → r ≤ 3 → ∀ (s : J) (B : Finset J), s ∉ B →
      #B ≤ j → ((lay E E₀ Q r).act (marked H L s)).exp.mass B ≤ (C * b) ^ #B * third #B := by
  obtain ⟨C₀, hC₀, key⟩ := Symmetric.derivative_square_le
  refine ⟨max 1 C₀, le_max_left _ _, ?_⟩
  intro J V Ω _ _ _ E E₀ Q H L j a b θ h hb r hr hr3 s B hs hB
  have C1 : 1 ≤ max 1 C₀ := le_max_left _ _
  rcases B.eq_empty_or_nonempty with rfl | n
  · simp [mass_exp_empty, third]
  have hM : ∀ i ∈ B, marked H L s i = H := fun i hi =>
    Function.update_of_ne (fun z : i = s => hs (z ▸ hi)) _ _
  have rhs : 0 ≤ (max 1 C₀ * b) ^ #B * third #B := mul_nonneg (by positivity) (third_nonneg _)
  rw [Family.mass, show ((lay E E₀ Q r).act (marked H L s)).exp B = _ from
    funext fun y => lay_exp E E₀ Q hr hM y]
  by_cases d : r ∣ #B
  · obtain ⟨l, hl⟩ := d
    have hl' : #B = l * r := by rw [hl, mul_comm]
    have l1 : 1 ≤ l := Nat.one_le_iff_ne_zero.2 fun z => by
      rw [z, zero_mul] at hl'; exact (card_pos.2 n).ne' hl'
    have lj : l ≤ j := (Nat.le_mul_of_pos_right l hr).trans (hl' ▸ hB)
    have op : 2 ≤ r → OpBound (⟨0, hr⟩ : Fin r) (act (fun _ : Fin r => H) (gap E E₀ Q))
        (b ^ r * (l:ℝ) ^ (-100 : ℝ)) := fun h2 =>
      (h.top r h2 hr3 _).mono (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast l1) (by exact_mod_cast lj) (by norm_num))
        (by positivity))
    have k := key r hr hr3 {i // i ∈ B} V l l1 (by simpa using hl')
      (act (fun _ => H) (gap E E₀ Q)) (act_symmetric H (gap_symmetric E E₀ Q hr)) (b ^ r)
      (h.low r hr hr3) ⟨0, hr⟩ op
    refine k.trans ?_
    rw [← hl', ← pow_mul, mul_comm r l, ← hl']
    change _ * third #B ≤ _
    refine mul_le_mul_of_nonneg_right ?_ (third_nonneg _)
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (pow_le_pow_left₀ hC₀.le (le_max_right _ _) l).trans
      (pow_le_pow_right₀ C1 (hl' ▸ Nat.le_mul_of_pos_right l hr))
  · have z : (fun y : {i // i ∈ B} → V => Tensor.removal
        (layerAt r (act (fun _ : Fin r => H) (gap E E₀ Q)) y) univ) = fun _ => 0 := by
      ext y
      exact Symmetric.removal_layer_eq_zero _ _ (by simpa using d)
    rw [z]
    simpa [size] using rhs

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
end
