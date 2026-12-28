module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality.Estimate
import Mathlib.Tactic.Positivity

/-! Spatial localization of the chosen first response.

`spatial` estimates a weighted transfer from a row bound. The response
is unique under its endpoint and range conditions. Thus all weighted
bounds hold for the same microscopic coefficients. A local linear
reading then has exponential decay. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality

open Boundary Response Real

theorem read_weight {I : Type*} {V : I → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, NormedSpace ℝ (V i)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : I → ℝ) (i : I) (A : V i →L[ℝ] F) (x : ∀ i, V i) :
    A (weight r x i) = exp (r i) • A (x i) :=
  map_smul A (exp (r i)) (x i)

variable {m : ℕ} {V E : Fin (m+1) → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] [∀ i, CompleteSpace (V i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {D : Chain ℝ V E} {ρ C δ : ℝ}
    {J : E 0 →L[ℝ] V 0} {L : ∀ j : Fin m, V j.castSucc →L[ℝ] V j.succ}
    {y w : ∀ i, V i} {b : E 0}

/-- Take `t` equal to the distance to the source center times the
inverse intermediate mesh and a fixed positive rate. The reading may
include the physical source scale. -/
theorem decay (P : ∀ i, V i ≃L[ℝ] V i) (Q : ∀ i, E i ≃L[ℝ] E i)
    (h : Stable (reweight P Q D) ρ C) (hd : 0 ≤ δ) (hm : budget C * δ ≤ 1/2)
    (hj : ‖conjugate (Q 0) (P 0) (J - D.B 0)‖ ≤ δ)
    (hl : ∀ j, ‖conjugate (P j.castSucc) (P j.succ) (L j - D.A j)‖ ≤ ‖ρ‖ ^ j.succ.val * δ)
    (hy : ∀ j : Fin m, y j.succ = D.A j (y j.castSucc))
    (hs : Normalized D J L y b w)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E 0 →L[ℝ] F)
    {H K t : ℝ} (ha : ‖A‖ ≤ H) (hk : ‖fun i => P i (y i)‖ ≤ K)
    (ht : ∀ c, A (Q 0 c) = exp t • A c) :
    ‖A b‖ ≤ H * (Response.price C δ * K) * exp (-t) := by
  have hp := h.budget_nonneg
  have he := (weighted P Q h hd hm hj hl hy hs).1.trans (mul_le_mul_of_nonneg_left hk
    (show 0 ≤ Response.price C δ by unfold Response.price; positivity))
  have hu := (A.le_opNorm (Q 0 b)).trans (mul_le_mul ha he (norm_nonneg _)
    ((norm_nonneg _).trans ha))
  rw [ht, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)] at hu
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality
