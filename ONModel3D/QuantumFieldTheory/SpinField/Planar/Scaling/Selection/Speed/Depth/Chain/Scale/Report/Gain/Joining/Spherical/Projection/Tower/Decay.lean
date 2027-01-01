module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Tower.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.High
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A simultaneous spatial and unweighted decay estimate for the
ladder, from a support transfer and the number of fine roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

namespace Tower

variable {m : ℕ} {X : Fin (m+1) → Type*} [∀ i, Fintype (X i)]
    {V : Fin (m+1) → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {E W Z I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype I]
    {ρ K : ℝ}

namespace Ladder

variable (a : Ladder V X E W Z I K) {b γ σ D M : ℝ}

structure Payment (a : Ladder V X E W Z I K) (b γ D M : ℝ) where
  f : ∀ i, Family (X i) (V i)
  weights : ∀ z i, (f i).Weights ((a.site i).P z) ((a.site i).r z)
  N : ∀ i : Fin m, X i.succ → Finset (X i.castSucc)
  number : ∀ i y, ((N i y).card:ℝ) ≤ M*b^3
  near : ∀ z i y, ∀ x ∈ N i y, (a.site i.succ).r z y - (a.site i.castSucc).r z x ≤ log 2
  transfer : ∀ (i : Fin m) v, (a.site i.castSucc).Q a.q v = 0 →
    ∃ t : Move (f i.castSucc) (f i.succ) (N i) (D*b^(-γ)), t.Transfers v (a.A i v)

theorem decay (h : a.Payment b γ D M) (hb : 1 ≤ b) (hσ : 0 < σ) (hγ : 6*σ ≤ γ-3)
    (hd : 0 ≤ D) (hm : 0 ≤ M) (hc : 2*D*M ≤ 4*K^2)
    (he : 4*gain (4*K^2)^2 * (b^(-σ))^2 ≤ 1/2) : a.Decay ((b^(-σ))^2) := by
  have hp := zero_lt_one.trans_le hb
  have hu := Real.rpow_le_one_of_one_le_of_nonpos hb (neg_nonpos.mpr hσ.le)
  have hv : 2*(D*b^(-γ))*(M*b^3) ≤ 4*K^2*((b^(-σ))^2)^3 := by
    refine le_trans (le_of_eq ?_) (mul_le_mul hc (high_rate hb hγ)
      (by positivity) (by positivity))
    ring
  refine ⟨by positivity, pow_le_one₀ (by positivity) hu,he,?_,?_⟩
  · intro i x hx
    obtain ⟨t,ht⟩ := h.transfer i x hx
    refine (t.control ht (by positivity) (by positivity)
      (h.number i)).trans (mul_le_mul_of_nonneg_right (le_trans ?_ hv) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
      (by norm_num : (1:ℝ) ≤ 2)) (by positivity)
  intro z i x hx
  obtain ⟨t,ht⟩ := h.transfer i x hx
  have hw := t.weighted (h.weights z _) (h.weights z _) (h.near z i) ht
  exact (t.doubled.control hw (by positivity) (by positivity) (h.number i)).trans
    (mul_le_mul_of_nonneg_right hv (norm_nonneg _))

end Ladder

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
