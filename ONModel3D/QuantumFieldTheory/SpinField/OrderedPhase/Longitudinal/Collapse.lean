module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Rank
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Contradiction
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination

/-! Independence of two images persists on an open interval of inclinations.
At each point of that interval a common scalar would yield the two
incompatible recurrences, even if the scalar varies with the inclination. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open Filter Set
open scoped Topology

variable {N m a₂ a₃ a₄ b e : ℝ}

/-- The degree-one rotation determines the common scalar. Canceling the
two powers of the transverse factor in the next degrees gives (8). -/
theorem recurrence_of_rotation {c d γ : ℝ} (hm : 0 < m) (hd : 0 < d)
    (h₁ : d^2 / 2 * (2 * a₂) = γ * (d * m))
    (h₂ : d^2 / 3 * (6 * a₃ * c) = γ * (d * (2 * a₂ * c)))
    (h₃ : d^2 / 4 * (12 * a₄ * c^2 + 12 * e) = γ * (d * (3 * a₃ * c^2 + 3 * b))) :
    (6 * a₃ * c) / 3 = a₂ / m * (2 * a₂ * c) ∧
      (12 * a₄ * c^2 + 12 * e) / 4 = a₂ / m * (3 * a₃ * c^2 + 3 * b) := by
  have hγ : γ = d * a₂ / m := by
    apply (eq_div_iff hm.ne').mpr
    apply mul_left_cancel₀ hd.ne'
    linear_combination -h₁
  have cancel {p q l : ℝ} (h : d^2 / l * p = γ * (d * q)) :
      p / l = a₂ / m * q := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd.ne')
    calc
      _ = d^2 / l * p := by ring
      _ = γ * (d * q) := h
      _ = _ := by rw [hγ]; ring
  exact ⟨cancel h₂,cancel h₃⟩

variable {E V : Type*} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem not_linearIndependent_of_recurrence (S T : ℝ → E →ₗ[ℝ] V)
    (hS : ∀ x, ContinuousOn (fun c => S c x) (Ioo (-1) 1))
    (hdep : ∀ c ∈ Ioo (-1 : ℝ) 1, ∀ x, ¬ LinearIndependent ℝ ![S c x,T c x])
    (hm : 0 < m) (ha₂ : 0 < a₂) (ham : a₂ < m)
    (h8 : ∀ c ∈ Ioo (-1 : ℝ) 1, ∀ γ : ℝ, T c = γ • S c →
      (6 * a₃ * c) / 3 = a₂ / m * (2 * a₂ * c) ∧
      (12 * a₄ * c^2 + 12 * e) / 4 = a₂ / m * (3 * a₃ * c^2 + 3 * b))
    (h9 : m - a₃ = (N + 2) * b ∧ a₂ - a₄ = (N + 4) * e)
    (c : ℝ) (hc : c ∈ Ioo (-1 : ℝ) 1) (x y : E) :
    ¬ LinearIndependent ℝ ![S c x,S c y] := by
  intro hi
  have ho : ∀ᶠ t in 𝓝 c, t ∈ Ioo (-1 : ℝ) 1 := isOpen_Ioo.mem_nhds hc
  have hxy : ContinuousAt (fun t => ![S t x,S t y]) c :=
    ((hS x).continuousAt ho).matrixVecCons
      (((hS y).continuousAt ho).matrixVecCons continuousAt_const)
  obtain ⟨u,v,huv,hsub⟩ := (ho.and (hxy.tendsto.eventually hi.eventually)).exists_Ioo_subset
  refine recurrence_contradiction_on_interval (huv.1.trans huv.2) hm ha₂ ham ?_ h9
  intro t ht
  obtain ⟨ht',hit⟩ := hsub ht
  obtain ⟨γ,hγ⟩ := exists_common_scalar_of_dependent (S t) (T t) (hdep t ht') hit
  exact h8 t ht' γ hγ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
