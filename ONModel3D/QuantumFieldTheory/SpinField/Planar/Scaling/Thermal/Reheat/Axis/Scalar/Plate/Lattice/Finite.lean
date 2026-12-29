module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Expansion
import Mathlib.Tactic.Linarith

/-! A finite list of magnetic approximants can be reduced to a single
approximant by minimizing the limiting difference of reflected squares. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice

open Critical Filter
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {S : LatticeFamily} {Q : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {X : ℕ → Ω → ℝ} {f : Probe → ℂ}

theorem measured.finite_visible (h : measured b a z X f) (hR : Realization S b a z Q)
    (hS : IsRawField S) (B : Scalar.Reflection Q) (hn : ∀ᶠ k in atTop, negative (X k))
    (hfinite : ∀ ε > (0:ℝ), ∃ (N : ℕ) (c : Fin N → Probe →₀ ℝ), ∀ᶠ k in atTop,
      ∃ j : Fin N, square (b k) (X k - polynomial (a k) (z k) (c j)) ≤ ε) :
    ∀ ε > (0:ℝ), ∃ c : Probe →₀ ℝ, ∀ᶠ k in atTop,
      square (b k) (X k - polynomial (a k) (z k) c) ≤ ε := by
  intro ε hε
  have hε' : 0 < ε/3 := div_pos hε (by norm_num)
  obtain ⟨N,c,hc⟩ := hfinite (ε/3) hε'
  obtain ⟨_,j,_⟩ := hc.exists
  let R (j : Fin N) (k : ℕ) := square (b k) (X k - polynomial (a k) (z k) (c j))
  let u (j : Fin N) := ‖Finsupp.linearCombination ℂ B.vector (lift (c j))‖^2 -
    2 * (Finsupp.linearCombination ℂ f (lift (c j))).re
  obtain ⟨j₀,_,hmin⟩ := Finset.exists_min_image Finset.univ u ⟨j,Finset.mem_univ j⟩
  have ht : ∀ᶠ k in atTop, ∀ j, |R j k - square (b k) (X k) - u j| < ε/3 := by
    refine eventually_all.mpr fun j => ?_
    have hlim : Tendsto (fun k => R j k - square (b k) (X k)) atTop (𝓝 (u j)) :=
      h.expand hR hS B hn (c j)
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hlim (ε/3) hε'
  refine ⟨c j₀,?_⟩
  filter_upwards [hc,ht] with k hk htk
  obtain ⟨j,hj⟩ := hk
  change R j₀ k ≤ ε
  change R j k ≤ ε/3 at hj
  linarith only [(abs_lt.mp (htk j₀)).2,(abs_lt.mp (htk j)).1,hmin j (Finset.mem_univ j),hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice
end
