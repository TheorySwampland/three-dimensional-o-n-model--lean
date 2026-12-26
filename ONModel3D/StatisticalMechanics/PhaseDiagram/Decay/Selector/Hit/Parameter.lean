module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Error
import Mathlib.Tactic

/-! Order of the choices in the projection estimate. First fix the precision
of the polynomial, then the regularization of the direction, and finally the
precision of the linear window. No bound on the degree of the polynomial is
required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter Set Weight
open scoped Topology

variable {m E A C η : ℝ}

/-- A bound on the total error, continuous at zero. -/
def budget (E A C τ : ℝ) : ℝ :=
  A * ((E + τ ^ 2) * (1 + 7 * τ ^ 2) + τ ^ 2 - E) + 3 * τ * C + 110 * τ

structure Parameter (m E A C η : ℝ) where
  τ : ℝ
  s : ℝ
  ε : ℝ
  P : Polynomial ℝ
  positive : 0 < τ
  regular : 0 < s
  precision : 0 < ε
  small : ε < m / 2
  tight : ε ≤ τ ^ 2
  total : budget E A C τ < η
  polynomial : 1 + orders (penalty P) ≤ 11 * τ ^ 2
  response : orders (Polynomial.X * P) ≤ 1 + 7 * τ ^ 2
  lower : (2 * s ^ 2 / (m / 2)) ^ 2 * allowance P ≤ τ ^ 2
  upper : (4 / s) ^ 2 * (3 * ε) ≤ τ ^ 2

theorem exists_parameter (hm : 0 < m) (E A C : ℝ) (hη : 0 < η) :
    Nonempty (Parameter m E A C η) := by
  have hb : Continuous (budget E A C) := by unfold budget; fun_prop
  obtain ⟨τ, hτ, hτ'⟩ := (eventually_mem_nhdsWithin.and
    ((hb.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      (gt_mem_nhds (show budget E A C 0 < η by simpa [budget])))).exists
  change 0 < τ at hτ
  obtain ⟨P, hP, hP'⟩ := exists_test (sq_pos_of_pos hτ)
  have hc : Continuous fun s : ℝ => (2 * s ^ 2 / (m / 2)) ^ 2 * allowance P := by fun_prop
  obtain ⟨s, hs, hs'⟩ := (eventually_mem_nhdsWithin.and
    ((hc.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      (gt_mem_nhds (show (2 * (0:ℝ) ^ 2 / (m / 2)) ^ 2 * allowance P < τ ^ 2 by
        simpa using sq_pos_of_pos hτ)))).exists
  change 0 < s at hs
  have he : Continuous fun ε : ℝ => (4 / s) ^ 2 * (3 * ε) := by fun_prop
  have h1 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < m / 2 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos hm))
  have h2 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < τ ^ 2 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sq_pos_of_pos hτ))
  obtain ⟨ε, hε, hε₁, hε₂, hε₃⟩ := (eventually_mem_nhdsWithin.and (h1.and (h2.and
    ((he.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      (gt_mem_nhds (show (4 / s) ^ 2 * (3 * 0) < τ ^ 2 by simpa using sq_pos_of_pos hτ)))))).exists
  exact ⟨⟨τ, s, ε, P, hτ, hs, hε, hε₁, hε₂.le, hτ', hP, hP', hs'.le, hε₃.le⟩⟩

theorem Parameter.estimate (q : Parameter m E A C η) (hm : 0 < m) (hmE : m ≤ E)
    {α v G U D F H : ℝ} (hα : 0 < α) (hA : α ≤ A) (hl : m - q.ε ≤ v) (hu : v ≤ m + q.ε)
    (hG : G / α ≤ v * orders (Polynomial.X * q.P) + q.τ ^ 2)
    (hU : U ≤ C) (hD : D ≤ 3 * q.ε) (hF : F ≤ 12 * q.τ ^ 2) (hH : H ≤ allowance q.P) :
    G + 3 * q.τ * U + q.τ⁻¹ * ((4 / q.s) ^ 2 * D + 9 * F +
      (2 * q.s ^ 2 / v) ^ 2 * H) < α * E + η := by
  have ht := q.positive
  have hv : m / 2 ≤ v := by linarith [q.small]
  have hv0 : 0 < v := (half_pos hm).trans_le hv
  have h1 : G ≤ α * E + A * ((E + q.τ ^ 2) * (1 + 7 * q.τ ^ 2) + q.τ ^ 2 - E) := by
    have h2 : v * orders (Polynomial.X * q.P) ≤ (E + q.τ ^ 2) * (1 + 7 * q.τ ^ 2) :=
      (mul_le_mul_of_nonneg_left q.response hv0.le).trans
        (mul_le_mul_of_nonneg_right (by linarith [q.tight]) (by positivity))
    have h3 : 0 ≤ (E + q.τ ^ 2) * (1 + 7 * q.τ ^ 2) + q.τ ^ 2 - E := by
      nlinarith [mul_nonneg (hm.le.trans hmE) (sq_nonneg q.τ), sq_nonneg (q.τ ^ 2)]
    have h4 := mul_le_mul_of_nonneg_right hA h3
    have h5 := (div_le_iff₀' hα).mp hG
    linarith [mul_le_mul_of_nonneg_left h2 hα.le]
  have h2 : (2 * q.s ^ 2 / v) ^ 2 * H ≤ q.τ ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hH (sq_nonneg _)).trans (le_trans ?_ q.lower)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by positivity) (half_pos hm) hv) 2)
        (allowance_pos _).le
  have h3 := (mul_le_mul_of_nonneg_left hD (sq_nonneg (4 / q.s))).trans q.upper
  have h4 : q.τ⁻¹ * ((4 / q.s) ^ 2 * D + 9 * F + (2 * q.s ^ 2 / v) ^ 2 * H) ≤ 110 * q.τ := by
    rw [inv_mul_le_iff₀ ht]
    linarith
  have h5 := q.total
  unfold budget at h5
  linarith [mul_le_mul_of_nonneg_left hU (show 0 ≤ 3 * q.τ by positivity)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
