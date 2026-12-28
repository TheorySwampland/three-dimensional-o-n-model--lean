module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Diagonal

/-! Uniform integrability near partial diagonals at each fixed order.
Split the forest weight at a fixed logarithmic height and estimate its
large part with a slightly higher, still integrable exponent. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall

open Filter
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Thermal.Dose.Forest (Dominated exponent exponent_pos cost cost_pos gain size size_pos
  positions mass)
open scoped Classical Topology

variable {I : Type} [Fintype I] [DecidableEq I] {M J n : ℕ} {C a : ℝ}

private theorem slack (he : exponent a J < 3) : ∃ a', a < a' ∧ exponent a' J < 3 := by
  unfold exponent at he ⊢
  have hp : 0 < 1 + 1 / (J : ℝ) := by positivity
  obtain ⟨a',ha',he'⟩ := exists_between ((lt_div_iff₀ hp).mpr he)
  exact ⟨a', ha', (lt_div_iff₀ hp).mp he'⟩

private theorem split_bound {a' δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hC : 0 < C) (ha : 0 < a) (ha' : a < a') (he : exponent a' J < 3)
    (hJ : 0 < J) (hn : 0 < n)
    {U : (I → LatticeBond) → ℝ} (hu : Dominated M n J a C U) :
    mass M n (fun x => if near δ n x then |U x| else 0) ≤
      floorCost I J a a' C η * (diagonalCost I M * δ ^ 3) +
        η * ((C * (2 * cost M (exponent a' J))) ^ Fintype.card I *
          (size (Fintype.card I) ^ Fintype.card I *
            size (Fintype.card I) ^ (-(gain a' J * Fintype.card I)))) := by
  obtain ⟨V,hV,h⟩ := inflate hu hC ha ha' hη
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (diagonal I M hn hδ.le)
    (floorCost_nonneg I J a a' η hC))
    (mul_le_mul_of_nonneg_left (hV.mass_bound hn hJ hC (ha.trans ha') he) hη.le))
  simp only [mass, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  by_cases hh : near δ n x
  · rw [ite_eq_left hh, ite_eq_left hh, mul_one]
    exact h x hx
  · rw [ite_eq_right hh, ite_eq_right hh, mul_zero, zero_add]
    positivity

/-- For each fixed order, choose the physical separation before choosing
the lattice spacing or the positions. -/
theorem small_near (I : Type) [Fintype I] [DecidableEq I] (M : ℕ)
    (hJ : 0 < J) (hC : 0 < C) (ha : 0 < a) (he : exponent a J < 3)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ n : ℕ, 0 < n → ∀ U : (I → LatticeBond) → ℝ,
      Dominated M n J a C U →
      mass M n (fun x => if near δ n x then |U x| else 0) ≤ ε := by
  obtain ⟨a', ha', he'⟩ := slack he
  let N := Fintype.card I
  let D := (C * (2 * cost M (exponent a' J))) ^ N *
    (size N ^ N * size N ^ (-(gain a' J * N)))
  have hm : Tendsto (fun η : ℝ => η * D) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul] using hi.mul_const D
  obtain ⟨η, hη, htail⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and (hm.eventually_lt_const (half_pos hε))).exists
  have hd : Tendsto (fun δ : ℝ => floorCost I J a a' C η * (diagonalCost I M * δ ^ 3))
      (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_pow (by decide : 3 ≠ 0), mul_zero] using
      ((hi.pow 3).const_mul (diagonalCost I M)).const_mul (floorCost I J a a' C η)
  obtain ⟨δ, hδ, hsmall⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
    (hd.eventually_lt_const (half_pos hε))).exists
  exact ⟨δ, hδ, fun n hn U hu =>
    (split_bound hδ hη hC ha ha' he' hJ hn hu).trans
      ((add_le_add hsmall.le htail.le).trans_eq (add_halves ε))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall
