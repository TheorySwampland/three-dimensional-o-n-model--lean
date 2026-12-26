module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Sum

/-! A signed first-order estimate for one ring, uniform in the
microscopic realization of the rows. The positive bound pays the
combined vacuum just once. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open NonGaussian.Bridge

noncomputable def price (d : ℕ) (L : ℝ) :=
  4 * ((d+2).factorial : ℝ) * (3*((d : ℝ)+L)^2 + (d+L) + 2)

theorem price_nonneg (d : ℕ) {L : ℝ} (hL : 0 ≤ L) : 0 ≤ price d L := by
  unfold price
  positivity

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {g : Graph I E}
    {v w : I → ℝ} {hv : 0 ≤ v} {hw : 0 ≤ w} {R : Units I} {L u : ℝ}
    {d : ℕ} {p n s t : I → ℕ}

theorem Control.errors (h : Control g v w hv hw R L u) (hf : R.Fits v w d p n s t) :
    Truncate.errors g v w hv hw p n s t ≤
      mass g (v+w) * price d L * u^2 * R.value p n s t := by
  have h₁ := h.cost hf
  have h₂ := h.swap.cost hf.exchange
  have h₃ := h.swap.cost hf.swap
  have h₄ := h.swap.swap.cost hf.exchange.swap
  rw [R.value_exchange] at h₂
  rw [R.value_swap] at h₃
  rw [R.swap.value_swap, R.value_exchange] at h₄
  refine (add_le_add (add_le_add h₁ h₂) (add_le_add h₃ h₄)).trans_eq ?_
  unfold budget price
  ring

theorem Control.truncate (h : Control g |v| |w| (abs_nonneg v) (abs_nonneg w) R L u)
    (hf : R.Fits |v| |w| d p n s t) :
    |counted g (v+w) p n s t - mass g w * Truncate.first g v w p n s t| ≤
      mass g (|v|+|w|) * price d L * u^2 * R.value p n s t :=
  (Truncate.bound g v w p n s t).trans (h.errors hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
