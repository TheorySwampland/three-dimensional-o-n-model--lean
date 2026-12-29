module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count.Center.Iteration

import Mathlib.Tactic.Positivity

/-! A local comparison at each center gives a power bound after
exhaustion and iteration below the endpoint separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Filter Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi twoPoint)
open scoped ENNReal

variable {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)} {d k : ℕ} {K : ℝ}

theorem local_dyadic_decay (hν : IsFreeBoundaryState betaChi ν) (hA : 64 ≤ (2:ℕ)^d)
    (hK : 0 < K)
    (hlocal : ∀ᶠ i : ℕ in atTop, ∀ T : ℕ, ∀ᶠ N : ℕ in atTop, ∀ z : ℤ, ∀ c ∈ slice T z,
      ∀ a b : ↥(box N), (↑(100*2^(i+k):ℕ):ℝ) ≤ ‖a.val-b.val‖ →
        sample 1 a b (touch c (2^(i+k)) ∩ confined z c ((2:ℕ)^d * 2^(i+k))) ≤
          4 * (ENNReal.ofReal (centerBudget ((2:ℕ)^d)) *
            sample 1 a b (confined z c ((2:ℕ)^d * 2^(i+k))) +
            ENNReal.ofReal K *
              sample 1 a b ((tight z (2^i))ᶜ ∩ confined z c ((2:ℕ)^d * 2^(i+k))))) :
    ∃ C > (0:ℝ), ∃ κ > (0:ℝ), ∀ (x y : Site) (z : ℤ) (r s : ℕ),
      z < x 0 → y 0 ≤ z → 1 ≤ r → 1 ≤ s → (s:ℝ) ≤ ‖x-y‖ → ∀ ε > (0:ℝ),
      ∀ᶠ N : ℕ in atTop, ∀ a b : ↥(box N), a.val = x → b.val = y →
        (mass z r a b).toReal ≤ C * ((r:ℝ)/s)^κ * twoPoint ν (y-x) + ε := by
  obtain ⟨i₀,h₀⟩ := eventually_atTop.mp hlocal
  let A : ℕ := 2^d
  let J := d+k+1
  have hJ : 0 < J := by unfold J; omega
  let q := 1-centerRate A K
  have hq₀ : 0 < q := sub_pos.mpr (centerRate_lt_one A hK.le)
  have hq₁ : q < 1 := sub_lt_self _ (centerRate_pos A hK.le)
  let κ := diameterExponent q J
  let C := ((2:ℝ)^(i₀+1+J))^κ
  refine ⟨C,by unfold C; positivity,κ,diameterExponent_pos hq₀ hq₁ hJ,?_⟩
  intro x y z r s hx hy hr hs hsep ε hε
  refine dyadic_decay hν hq₀ hq₁ hJ hr hs hε (j₀ := i₀) ?_
  intro i hi hscale e he
  have hstep : 2^(i+J) = 2*(A*2^(i+k)) := by
    simp only [J,A,pow_add,pow_one]
    ac_rfl
  have hwide : 100*2^(i+k) ≤ s := by
    calc
      _ ≤ (2*A)*2^(i+k) := Nat.mul_le_mul_right _ (by change 100 ≤ 2*(2:ℕ)^d; omega)
      _ = 2^(i+J) := by rw [hstep,Nat.mul_assoc]
      _ ≤ s := hscale
  have hdist : (↑(100*2^(i+k):ℕ):ℝ) ≤ ‖x-y‖ := (Nat.cast_le.mpr hwide).trans hsep
  have hsmall : (2:ℕ)^i ≤ 2^(i+k) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
  have hA' : 2 ≤ A := (by decide : 2 ≤ 64).trans hA
  rw [hstep]
  refine eventually_center_contraction hν hA' hK hsmall he hx hy (l := 2^(i+k)) ?_
  intro c hc
  obtain ⟨T,hT⟩ := (eventually_subset_box ({c} : Finset Site)).exists
  have hmem : c ∈ slice T z := mem_filter.mpr ⟨hT (by simp),hc⟩
  filter_upwards [h₀ i hi T] with N hN a b ha hb
  exact hN z c hmem a b (by simpa only [ha,hb] using hdist)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
