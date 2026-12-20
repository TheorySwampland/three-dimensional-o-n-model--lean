module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.ReadTerm
import Mathlib.Tactic.LinearCombination

/-! All external factors equal their first-order exponential approximants.
Since the occurrences are distinct, ray concavity holds for the full
product before the approximation limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open MeasureTheory
open scoped ComplexConjugate

namespace Term

variable {V κ : Type} [DecidableEq κ] [Fintype κ] (G : κ → Term V)

theorem read_edge {k : κ} {i j : V} {A B : ℝ} (he : G k = edge i j A B)
    (s t : ℝ) (ω : V → Rotor) :
    localValue G k s t ω = 1 + (s : ℂ) * reading t ω (G k) := by
  have hd : (G k).double = true := by rw [he]; rfl
  rw [localValue,he,external,factor_bond (by simp [ports]) (by simp [ports])
    (by simp [ports]) (by simp [ports]) (x_wire G k) (y_wire G k) (X_wire G hd) (Y_wire G hd)]
  simp only [read_two G k hd,he,vertex,reading]
  simp [x,y,X,Y,pin,bondEnergy,axis,-Complex.mul_re]
  have hc := Complex.add_conj (complexSpin (ω i) * conj (complexSpin (ω j)))
  simp only [map_mul,starRingEnd_self_apply,Complex.ofReal_mul,Complex.ofReal_ofNat] at hc
  linear_combination ((s : ℂ) * A / 2) * hc

theorem localValue_eq (k : κ) (s t : ℝ) (ω : V → Rotor) :
    localValue G k s t ω = 1 + (s : ℂ) * reading t ω (G k) := by
  cases he : G k <;> rw [← he]
  · exact read_edge G he s t ω
  · exact read_field G he s t ω
  · exact read_plus G he s t ω
  · exact read_minus G he s t ω

omit [DecidableEq κ] in
theorem ray_polynomial [Fintype V] (w : V → Profile) (hg : ∀ k, (G k).Admissible)
    {s : ℝ} (hs : 0 ≤ s) (hc : ∀ k, s * (G k).cap ≤ 1) :
    RayBound (fun t : ℝ => (∫ ω, ∏ k, (1 + (s : ℂ) * reading t ω (G k)) ∂productLaw w).re) := by
  classical
  have h := (layout G).ray w
    (e := fun k => (G k).degree) (g := fun k => external s k (G k))
    (fun k => external_regular hs k (hg k) (hc k))
    (fun k => external_supported s k (G k))
    (slots_bound G) (origin_nonneg G) (slope_nonneg G)
    (assign_support G _) (assign_support G _)
  change RayBound (fun t : ℝ => (∫ ω, ∏ k, localValue G k s t ω ∂productLaw w).re) at h
  simp_rw [localValue_eq] at h
  exact h

end Term

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
