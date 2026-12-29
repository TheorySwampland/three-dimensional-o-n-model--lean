module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Cut.Square
import Mathlib.Tactic.Linarith

/-! Finite trace-test errors contract under channels. The Kosaki quadratic
form decreases under their pullback by the two Schwarz inequalities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel

open Matrix
open UniqueCFT.Entropy.Kosaki
open scoped Matrix.Norms.L2Operator MatrixOrder

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

def Close (δ : ℝ) (ρ σ : Matrix A A ℝ) : Prop :=
  ∀ X : Matrix A A ℝ, |((ρ - σ) * X).trace| ≤ δ * ‖X‖

theorem Close.mono {δ ε : ℝ} {ρ σ : Matrix A A ℝ} (h : Close δ ρ σ) (he : δ ≤ ε) :
    Close ε ρ σ := fun X => (h X).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

theorem Close.trans {δ ε : ℝ} {ρ σ τ : Matrix A A ℝ}
    (h : Close δ ρ σ) (h' : Close ε σ τ) : Close (δ + ε) ρ τ := by
  intro X
  have he : ρ - τ = ρ - σ + (σ - τ) := by abel
  rw [he, Matrix.add_mul, trace_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h X) (h' X))

theorem Close.map {δ : ℝ} {ρ σ : Matrix A A ℝ} (h : Close δ ρ σ)
    (hδ : 0 ≤ δ) (c : Channel A B) : Close δ (c.map ρ) (c.map σ) := by
  intro X
  rw [Matrix.sub_mul, trace_sub, c.map_adjoint, c.map_adjoint, ← trace_sub, ← Matrix.sub_mul]
  exact (h _).trans (mul_le_mul_of_nonneg_left (c.pull_norm_le X) hδ)

theorem map_positive (c : Channel A B) {ρ : Matrix A A ℝ} (h : ρ.PosSemidef) :
    (c.map ρ).PosSemidef := by
  refine posSemidef_sum _ fun i _ => ?_
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact h.mul_mul_conjTranspose_same (c.op i)

theorem trace_map (c : Channel A B) (ρ : Matrix A A ℝ) : (c.map ρ).trace = ρ.trace := by
  rw [← Matrix.mul_one (c.map ρ), c.map_adjoint, c.pull_one, Matrix.mul_one]

private theorem trace_mono {ρ X Y : Matrix A A ℝ} (hρ : ρ.PosSemidef) (h : X ≤ Y) :
    (ρ * X).trace ≤ (ρ * Y).trace := by
  have hh := Cut.positive hρ (Matrix.le_iff.mp h)
  rwa [Matrix.mul_sub, trace_sub, sub_nonneg] at hh

theorem objective_pull (c : Channel A B) {ρ σ : Matrix A A ℝ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {t : ℝ} (ht : 0 ≤ t) (X : Matrix B B ℝ) :
    objective (c.map ρ) (c.map σ) t X ≤ objective ρ σ t (c.pull X) := by
  have h₁ := trace_mono hρ (c.schwarz X)
  have h₂ := c.schwarz Xᵀ
  rw [transpose_transpose, c.pull_transpose, transpose_transpose] at h₂
  have h₃ := trace_mono hσ h₂
  simp only [objective, c.map_adjoint]
  exact sub_le_sub le_rfl (add_le_add (mul_le_mul_of_nonneg_left h₁ ht) h₃)

theorem objective_tensor_pull (c : Channel A B) (d : Channel C D)
    {ρ : Matrix (A × C) (A × C) ℝ} (hρ : ρ.PosSemidef) {t : ℝ} (ht : 0 ≤ t)
    (X : Matrix (B × D) (B × D) ℝ) :
    objective ((c.tensor d).map ρ) (UniqueCFT.Entropy.Mutual.product ((c.tensor d).map ρ)) t X ≤
      objective ρ (UniqueCFT.Entropy.Mutual.product ρ) t ((c.tensor d).pull X) := by
  rw [c.product d ρ]
  exact (c.tensor d).objective_pull hρ (UniqueCFT.Entropy.Mutual.product_posSemidef hρ) ht X

theorem Close.objective_le {δ t K : ℝ} {ρ σ τ χ X : Matrix A A ℝ}
    (h : Close δ ρ σ) (hp : Close (2 * δ) τ χ) (hδ : 0 ≤ δ)
    (ht : 0 ≤ t) (hx : ‖X‖ ≤ K) :
    objective ρ τ t X ≤ objective σ χ t X + δ * (2 * K + (t + 2) * K ^ 2) := by
  have htX : ‖Xᵀ‖ = ‖X‖ := by rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  have hs : ‖X‖ * ‖X‖ ≤ K ^ 2 := by
    rw [← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h₁ := l2_opNorm_mul Xᵀ X
  have h₂ := l2_opNorm_mul X Xᵀ
  rw [htX] at h₁ h₂
  have ha := (abs_le.mp ((h X).trans (mul_le_mul_of_nonneg_left hx hδ))).2
  have hb := (abs_le.mp ((h (Xᵀ * X)).trans
    (mul_le_mul_of_nonneg_left (h₁.trans hs) hδ))).1
  have hc := (abs_le.mp ((hp (X * Xᵀ)).trans
    (mul_le_mul_of_nonneg_left (h₂.trans hs) (mul_nonneg zero_le_two hδ)))).1
  simp only [Matrix.sub_mul, trace_sub] at ha hb hc
  have hd := mul_le_mul_of_nonneg_left hb ht
  unfold objective
  nlinarith only [ha, hc, hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel
end
