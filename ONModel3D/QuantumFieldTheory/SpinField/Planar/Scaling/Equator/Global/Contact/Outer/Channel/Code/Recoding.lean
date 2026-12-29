module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Chain

/-! A coarse read contracts the encoder error. A redraw contributes
its error once, before decoding to the target. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel

open Matrix

variable {A B C D E F K L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F] [Fintype K] [Fintype L] [DecidableEq A] [DecidableEq B]
  [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]
  [DecidableEq K] [DecidableEq L]

theorem coarsen_encoder (ea : Channel A C) (eb : Channel B D)
    (ca : Channel C K) (cb : Channel D L)
    {σ : Matrix (A × B) (A × B) ℝ} {τ : Matrix (C × D) (C × D) ℝ}
    {τ₀ : Matrix (K × L) (K × L) ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : Close ε τ ((ea.tensor eb).map σ)) (hc : (ca.tensor cb).map τ = τ₀) :
    Close ε τ₀ (((ca.comp ea).tensor (cb.comp eb)).map σ) := by
  rw [map_tensor_comp, ← hc]
  exact h.map hε (ca.tensor cb)

theorem restore_decoder (da : Channel C E) (db : Channel D F)
    (ra : Channel K C) (rb : Channel L D)
    {ρ : Matrix (E × F) (E × F) ℝ} {τ : Matrix (C × D) (C × D) ℝ}
    {τ₀ : Matrix (K × L) (K × L) ℝ} {δ ε : ℝ} (hε : 0 ≤ ε)
    (h : Close δ ρ ((da.tensor db).map τ)) (hr : Close ε τ ((ra.tensor rb).map τ₀)) :
    Close (δ + ε) ρ (((da.comp ra).tensor (db.comp rb)).map τ₀) := by
  rw [map_tensor_comp]
  exact h.trans (hr.map hε (da.tensor db))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel
end
