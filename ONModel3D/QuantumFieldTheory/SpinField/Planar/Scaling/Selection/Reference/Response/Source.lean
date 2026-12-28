module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response.Linear
import Mathlib.Tactic.Positivity

/-! Undo the source normalization, whose weight runs in the direction
opposite to that of the residual. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response

open Boundary

variable {m : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] {V : Fin (m+1) → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)] {u : 𝕜}

def source (u : 𝕜) : (∀ i, V i) →ₗ[𝕜] (∀ i, V i) where
  toFun x i := u ^ (m - i.val) • x i
  map_add' x y := by ext i; simp [smul_add]
  map_smul' c x := by ext i; simp [smul_comm c]

theorem inverse (hu : u ≠ 0) (y : ∀ i, V i) : source u (source u⁻¹ y) = y := by
  ext i
  change u ^ (m - i.val) • u⁻¹ ^ (m - i.val) • y i = y i
  rw [inv_pow, smul_inv_smul₀ (pow_ne_zero _ hu)]

theorem step (hu : u ≠ 0) (y : ∀ i, V i) (j : Fin m)
    (L : V j.castSucc →L[𝕜] V j.succ) :
    source u y j.succ = L (source u y j.castSucc) ↔
      y j.succ = (u • L) (y j.castSucc) := by
  change u ^ (m - j.succ.val) • y j.succ = L (u ^ (m - j.castSucc.val) • y j.castSucc) ↔
    y j.succ = u • L (y j.castSucc)
  rw [map_smul, show m - j.castSucc.val = (m - j.succ.val) + 1 by
    rw [Fin.val_castSucc, Fin.val_succ]; omega, pow_succ, mul_smul,
    smul_right_inj (pow_ne_zero _ hu)]

theorem source_bound (hu : u ≠ 0) {y : ∀ i, V i} {K : ℝ} (hk : 0 ≤ K)
    (hy : ∀ i, ‖y i‖ ≤ ‖u‖ ^ (m - i.val) * K) : ‖source u⁻¹ y‖ ≤ K := by
  refine (pi_norm_le_iff_of_nonneg hk).mpr fun i => ?_
  change ‖u⁻¹ ^ (m - i.val) • y i‖ ≤ K
  rw [norm_smul, norm_pow, norm_inv, inv_pow]
  exact (inv_mul_le_iff₀ (pow_pos (norm_pos_iff.mpr hu) _)).mpr (hy i)

variable {E : Fin (m+1) → Type*} [∀ i, CompleteSpace (V i)]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
  {D : Chain 𝕜 V E} {ρ : 𝕜} {C δ : ℝ}
  {J : E 0 →L[𝕜] V 0} {L A : ∀ j : Fin m, V j.castSucc →L[𝕜] V j.succ}

/-- A common linear response on any test space. No choice is made
separately for different tests. -/
theorem physical (h : Stable D ρ C) (hu : u ≠ 0) (hd : 0 ≤ δ)
    (hm : budget C * δ ≤ 1/2) (hj : ‖J - D.B 0‖ ≤ δ)
    (ha : ∀ j, D.A j = u • A j)
    (hl : ∀ j, ‖u • L j - D.A j‖ ≤ ‖ρ‖ ^ j.succ.val * δ)
    {F : Type*} [AddCommGroup F] [Module 𝕜 F] (Y : F →ₗ[𝕜] (∀ i, V i))
    (hy : ∀ f (j : Fin m), Y f j.succ = A j (Y f j.castSucc)) :
    ∃ (b : F →ₗ[𝕜] E 0) (v : F →ₗ[𝕜] (∀ i, V i)), ∀ f,
      v f 0 = J (b f) ∧
      (∀ j : Fin m, v f j.succ = L j (v f j.castSucc)) ∧
      ‖b f‖ ≤ ‖u‖ ^ m * (price C δ * ‖source u⁻¹ (Y f)‖) ∧
      ∀ i, ‖v f i - Y f i‖ ≤ ‖u‖ ^ (m - i.val) *
        (‖ρ‖ ^ i.val * (price C δ * ‖source u⁻¹ (Y f)‖)) := by
  obtain ⟨b, w, he⟩ := linear (L := fun j => u • L j) h hd hm hj hl
  let Z := (source u⁻¹).comp Y
  refine ⟨u ^ m • b.comp Z, (source u).comp (Z + w.comp Z), fun f => ?_⟩
  have hz : source u (Z f) = Y f := inverse hu _
  have hr (j : Fin m) : Z f j.succ = D.A j (Z f j.castSucc) := by
    rw [ha, ← step hu, hz, hy]
  obtain ⟨hb, hw, hs⟩ := he (Z f)
  have hn := hs hr
  change source u (Z f + w (Z f)) 0 = J (u ^ m • b (Z f)) ∧ _
  refine ⟨?_, fun j => (step hu (Z f + w (Z f)) j (L j)).mpr (hn.layer j), ?_, fun i => ?_⟩
  · rw [map_smul]
    change u^(m - (0 : Fin (m+1)).val) • (Z f 0 + w (Z f) 0) = _
    rw [Fin.val_zero, Nat.sub_zero, hn.initial]
  · change ‖u ^ m • b (Z f)‖ ≤ _
    rw [norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left hb (pow_nonneg (norm_nonneg _) _)
  · change ‖source u (Z f + w (Z f)) i - Y f i‖ ≤ _
    rw [map_add, Pi.add_apply, hz, add_sub_cancel_left]
    change ‖u ^ (m - i.val) • w (Z f) i‖ ≤ _
    rw [norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hw i) (pow_nonneg (norm_nonneg _) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response
