module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Spacious
import Mathlib.Tactic.Positivity

/-! Preserve the actual tuning when a slot is repriced, and keep its geometry valid at a weaker protection radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

variable {κ : Type} {F G : Frame κ} {N : Tuning κ} {U : ℝ}

theorem Margins.transfer (h : Margins F N) (hp : G.period = F.period) (hl : G.long = F.long)
    (ha : G.protect = F.protect) (normal : Fin 2 → κ → ℝ) (vacuum : κ → ℝ) :
    Margins G {N with normal := normal, vacuum := vacuum} := by
  have hr : G.ratio.val = F.ratio.val := by
    change G.period^G.long = F.period^F.long
    rw [hp,hl]
  refine ⟨h.core,?_,?_,?_,?_,?_,?_,h.grid⟩
  · rw [ha,hp]; exact h.shell
  · rw [ha,hp]; exact h.margin
  · rw [ha,hp]; exact h.pair
  · rw [ha,hp]; exact h.fine
  · rw [ha,hp]; exact h.finer
  rw [ha,hp,hr]
  exact h.soft

theorem Margins.weaken (h : Margins {F with protect := U} N)
    (hL : 0 ≤ F.protect) (hU : F.protect ≤ U) : Margins F N := by
  have hp := pow_pos F.period_pos N.hollow
  have hq := F.ratio.property
  have hs := mul_le_mul_of_nonneg_left hU (by norm_num : (0:ℝ) ≤ 32)
  have ht := mul_le_mul_of_nonneg_right hs hp.le
  refine ⟨h.core,hs.trans h.shell,?_,?_,ht.trans h.fine,ht.trans h.finer,?_,h.grid⟩
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hL hU 2) (by norm_num : (0:ℝ) ≤ 64)) F.period_pos.le).trans h.margin
  · exact (mul_le_mul_of_nonneg_left hU (by norm_num : (0:ℝ) ≤ 16)).trans h.pair
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hq.le) hp.le).trans h.soft

theorem Margins.ample (h : Margins F N) : ∀ᶠ K : ℝ in Filter.atTop, Ample F N K := by
  filter_upwards [rates (geometry F) (dimensions N) (capSize (geometry F))] with K hk
  exact ⟨h.transfer (G := geometry F) rfl rfl rfl 0 0,hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
