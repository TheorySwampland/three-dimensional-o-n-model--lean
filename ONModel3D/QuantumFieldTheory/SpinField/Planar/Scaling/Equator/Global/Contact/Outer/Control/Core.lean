module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Choose the singular-value bound independently of the size of the
matrix. A separate choice at each small parameter gives an integrable
bound for the untruncated optimum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Filter Matrix MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Kosaki UniqueCFT.Entropy.Mutual
open scoped Matrix.Norms.L2Operator MatrixOrder Topology Kronecker

namespace Control

variable {C p t ε : ℝ}

theorem level (hp : 1 < p) (hC : 0 ≤ C) (ht : 0 < t) (hε : 0 < ε) :
    ∃ u K : ℝ, 1 ≤ u ∧ 0 < K ∧ Real.exp u = t*K^2 ∧ C/u^p/t ≤ ε := by
  let u := 1 + C/(ε*t)
  have hu : 1 ≤ u := le_add_of_nonneg_right (div_nonneg hC (mul_pos hε ht).le)
  have hu' := zero_lt_one.trans_le hu
  refine ⟨u,Real.sqrt (Real.exp u/t),hu,by positivity,?_,?_⟩
  · rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ ht.ne']
  rw [div_le_iff₀ ht,div_le_iff₀ (by positivity : 0 < u^p),mul_comm]
  exact (div_le_iff₀ (mul_pos hε ht)).mp
    ((le_add_of_nonneg_left zero_le_one).trans (Real.self_le_rpow_of_one_le hu hp.le))

variable {D : Type*} [Fintype D] [DecidableEq D] {ρ σ : Matrix D D ℝ}

theorem dominated (h : Soft ρ σ C p) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hr : ρ.trace = 1) (ht : 0 < t)
    (hcut : ∀ {K E : ℝ}, 0 < K →
      (∀ P : Matrix D D ℝ, Pᵀ = P → P*P = P →
        (ρ*P).trace ≤ (t*K^2)*(σ*P).trace + E) →
      ∀ X : Matrix D D ℝ, ∃ Y : Matrix D D ℝ, ‖Y‖ ≤ K ∧
        objective ρ σ t X ≤ objective ρ σ t Y + E/t)
    (hlow : ∀ {K : ℝ} {Y : Matrix D D ℝ}, ‖Y‖ ≤ K → objective ρ σ t Y ≤ 2*K) :
    integrand (value ρ σ) t ≤ Envelope.bound C p t := by
  rw [Envelope.bound,integrand]
  split_ifs with hsmall
  · obtain ⟨hu,he⟩ := Envelope.small ht hsmall
    have hv := h _ hu
    rw [he] at hv
    refine (sub_le_self _ (by positivity : 0 ≤ 1/(1+t))).trans (ciSup_le ?_)
    intro X
    obtain ⟨Y,hY,hy⟩ := hcut (by positivity) hv X
    refine hy.trans (add_le_add (hlow hY) (le_of_eq ?_))
    ring
  exact sub_le_sub (value_le hρ hσ hr ht) le_rfl

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
