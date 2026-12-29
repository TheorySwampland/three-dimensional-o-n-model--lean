module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Response.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Neighbor
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! The common nonzero response at all fixed shifts bounds the original
mesh costs on finite blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Submodule ℝ E}
    {l : Filter ℕ} [l.IsCountablyGenerated] {w ε : ℕ → ℝ} {Z : ℕ → E}

@[local simp] private theorem move_zero (n : ℕ) : move 0 n = n := by simp [move]

/-- A sequentially persistent nonzero response is bounded below
uniformly relative to the cost at the high steps. -/
theorem MeshReading.lower (h : MeshReading l w ε U Z) (hw : ∀ n, 0 < w n) :
    ∃ c > (0 : ℝ), ∀ᶠ n in l, 2 * ε n ≤ w n → c * w n ≤ ‖Z n‖ := by
  have hprod : ∀ᶠ p : ℝ × ℕ in atTop ×ˢ l,
      2 * ε p.2 ≤ w p.2 → p.1⁻¹ * w p.2 ≤ ‖Z p.2‖ := by
    by_contra! hbad
    obtain ⟨q, hq, hbadq⟩ := exists_seq_forall_of_frequently hbad
    obtain ⟨k, hk, v, _, hv, hlim⟩ := h (fun a => (q a).2) hq.snd (fun a => (hbadq a).1)
    have hzero : Tendsto (fun a => ‖(w (q (k a)).2)⁻¹ • Z (q (k a)).2‖) atTop (𝓝 ‖v‖) := by
      simpa using (hlim 0).norm
    have hinv : Tendsto (fun a => (q (k a)).1⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hq.fst.comp hk.tendsto_atTop)
    have hsmall : ∀ᶠ a in atTop, ‖(w (q (k a)).2)⁻¹ • Z (q (k a)).2‖ ≤ (q (k a)).1⁻¹ := by
      apply Eventually.of_forall
      intro a
      rw [norm_smul_of_nonneg (inv_nonneg.mpr (hw _).le), inv_mul_le_iff₀ (hw _)]
      simpa only [mul_comm] using (hbadq (k a)).2.le
    exact hv (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto hzero hinv hsmall))
  obtain ⟨a, ha, hbound⟩ := ((eventually_gt_atTop (0 : ℝ)).and hprod.curry).exists
  exact ⟨a⁻¹, inv_pos.mpr ha, hbound⟩

private theorem MeshReading.shift_small (h : MeshReading l w ε U Z) (hw : ∀ n, 0 < w n)
    {δ : ℝ} (hδ : 0 < δ) (j : ℤ) :
    ∀ᶠ n in l, 2 * ε n ≤ w n → ‖Z (move j n) - Z n‖ ≤ δ * w n := by
  by_contra! hbad
  obtain ⟨n, hn, hbadn⟩ := exists_seq_forall_of_frequently hbad
  obtain ⟨k, _, v, _, _, hlim⟩ := h n hn (fun a => (hbadn a).1)
  have hzero : Tendsto (fun a => (w (n (k a)))⁻¹ • Z (n (k a))) atTop (𝓝 v) := by
    simpa using hlim 0
  have hdiff := ((hlim j).sub hzero).norm
  rw [sub_self, norm_zero] at hdiff
  have hlarge : ∀ᶠ a in atTop,
      δ ≤ ‖(w (n (k a)))⁻¹ • Z (move j (n (k a))) - (w (n (k a)))⁻¹ • Z (n (k a))‖ := by
    apply Eventually.of_forall
    intro a
    rw [← smul_sub, norm_smul_of_nonneg (inv_nonneg.mpr (hw _).le), le_inv_mul_iff₀ (hw _)]
    simpa only [mul_comm] using (hbadn (k a)).2.le
  exact hδ.not_ge (ge_of_tendsto hdiff hlarge)

theorem MeshReading.uniform (h : MeshReading l w ε U Z) (hl : l ≤ atTop)
    (hw : ∀ n, 0 < w n)
    (hε : ∀ k : ℕ, ∀ᶠ n in l, ∀ i, Nat.dist n i ≤ k → ε n ≤ 2 * ε i)
    (hb : ∀ n, ε n ≤ w n) {C : ℝ} (hC : 0 < C)
    (hu : ∀ᶠ n in atTop, ‖Z n‖ ≤ C * w n) :
    ∃ K : ℝ, 1 ≤ K ∧ Uniform l w K := by
  obtain ⟨c, hc, hd⟩ := h.lower hw
  exact ⟨max 4 (2 * C / c), (by norm_num : (1 : ℝ) ≤ 4).trans (le_max_left _ _),
    neighbor hl hε hb hc hC hu hd (h.shift_small hw (half_pos hc))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial
end
