module

public import ONModel3D.StatisticalMechanics.Susceptibility.Annulus.Axis
public import ONModel3D.StatisticalMechanics.Susceptibility.Annulus.Field
public import ONModel3D.StatisticalMechanics.Susceptibility.Annulus.Width
public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Mass

/-! The axial product bound of response/annulus.md (1), given the
positive-field moment estimates. For every large R choose a single
field of susceptibility 8X_R, then apply the same exterior comparison
in all three coordinate directions. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Annulus

open Filter PhaseDiagram

variable {N : ℕ+} {β : ℝ} {i j k : Fin N} {p : ℕ}

theorem bound_of_input (hN : 3 ≤ N.val) (hij : i ≠ j)
    (hd : β ∈ divergenceSet N) (hz : spontaneousMagnetization N β = 0)
    (hp : (p = 2 ∧ N.val ≤ 4) ∨ p = 3) (hm : Input β i j p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℕ in atTop, ∀ k : Fin 3,
      c * Real.log R ≤ (R : ℝ) * correlation (isotropicState N β) (Pi.single k (R : ℤ)) *
        boxSum (isotropicState N β) R := by
  have h₂ : 2 ≤ N.val := by omega
  have hb := Common.boundary h₂ hd hz
  obtain ⟨A, hA, he⟩ := exterior hb hij
  obtain ⟨K, hK, hq⟩ := hm.quarter (by omega)
  obtain ⟨hs, hl⟩ := growth hb
  refine ⟨1 / (89856 * A * K ^ 2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hs.eventually_gt_atTop 1, hs.eventually hq, hl]
    with R hR hX hqR hlog
  have hX' := zero_lt_one.trans hX
  obtain ⟨t, ht, ht', hm'⟩ := Kernel.mass_attains h₂ hij hd hz hX'
  have ht₁ : t ≤ 1 := ht'.trans (div_le_one_of_le₀ hX.le hX'.le)
  have hcost := hqR t ht ht₁ hm'
  intro a
  have ha : 0 ≤ correlation (isotropicState N β) (Pi.single a (R : ℤ)) := (hb.point _).1
  refine log_product hX hK hA rfl hlog ?_
  exact field_comparison hN hij hd.1 ht hp (by positivity) (mul_pos hK (width_pos hX))
    hm' rfl (he R hR a) hcost

theorem bound (hN : 3 ≤ N.val) (hij : i ≠ j) (_hik : i ≠ k) (_hjk : j ≠ k)
    (hd : β ∈ divergenceSet N) (hz : spontaneousMagnetization N β = 0)
    (h₂ : Input β i j 2) (h₃ : 5 ≤ N.val → Input β i j 3) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℕ in atTop, ∀ k : Fin 3,
      c * Real.log R ≤ (R : ℝ) * correlation (isotropicState N β) (Pi.single k (R : ℤ)) *
        boxSum (isotropicState N β) R := by
  by_cases h : N.val ≤ 4
  · exact bound_of_input hN hij hd hz (.inl ⟨rfl, h⟩) h₂
  exact bound_of_input hN hij hd hz (.inr rfl) (h₃ (by omega))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Annulus
