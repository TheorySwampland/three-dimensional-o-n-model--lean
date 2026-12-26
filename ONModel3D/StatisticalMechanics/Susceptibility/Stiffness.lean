module

public import ONModel3D.StatisticalMechanics.Susceptibility.Moment.Planar
public import ONModel3D.StatisticalMechanics.Susceptibility.Root.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Orthogonal.Result

/-! Uniform lower bounds for the positive-field angular stiffness in the divergent region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility

open MeasureTheory
open scoped InnerProductSpace

/-- Strictly better than a square root in the XY case and a square root
throughout the unit interval of fields for higher spin dimensions. -/
theorem field_stiffness_lower_bound (N : ℕ+) (hN : 2 ≤ N.val) :
    ∃ γ : ℝ, 0 < γ ∧ (if N.val = 2 then γ < 1 / 2 else γ = 1 / 2) ∧
      ∀ K : Set ℝ, (N.val = 2 ∨ (IsCompact K ∧ K ⊆ Set.Ioi 0)) →
        ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ (3 ≤ N.val → h₀ = 1) ∧
          ∀ β ∈ K ∩ divergenceSet N, ∀ h ∈ Set.Ioc (0 : ℝ) h₀,
            ∀ e u : Spin N, ⟪e.val, u.val⟫_ℝ = 0 →
              ∀ ν : ProbabilityMeasure (SpinConfiguration N), IsTranslationInvariant ν →
                ExternalField.IsFieldGibbs β e h ν →
                Summable (transverseMoment ν u) ∧ c * h ^ γ ≤ fieldStiffness ν u h := by
  by_cases h : N.val = 2
  · have h₂ : N = 2 := Subtype.ext h
    subst N
    obtain ⟨γ,c,h₀,hγ,hγ',hc,hh₀,hl⟩ := Moment.strict
    refine ⟨γ,hγ,by simpa using hγ',fun K _ => ⟨c/6,h₀,by positivity,hh₀,?_,?_⟩⟩
    · intro h3
      exact False.elim ((by decide : ¬3 ≤ (2:ℕ)) h3)
    intro β hβ t ht e u heu ν hν hg
    obtain ⟨hs,hw,_⟩ := Orthogonal.transfer hN (i := 0) (j := 1) (by decide)
      hβ.2.1 ht.1 e u heu ν hν hg
    refine ⟨hs,le_trans ?_ hw⟩
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hl β hβ.2 t ht) (by norm_num)
  have h3 : 3 ≤ N.val := by omega
  refine ⟨1/2,by norm_num,by simp [h],?_⟩
  intro K hK
  obtain ⟨hc,hp⟩ := hK.resolve_left h
  let i : Fin N := ⟨0,by omega⟩
  let j : Fin N := ⟨1,by omega⟩
  let k : Fin N := ⟨2,by omega⟩
  have hij : i ≠ j := fun H => (by decide : 0 ≠ (1:ℕ)) (congrArg Fin.val H)
  have hik : i ≠ k := fun H => (by decide : 0 ≠ (2:ℕ)) (congrArg Fin.val H)
  have hjk : j ≠ k := fun H => (by decide : 1 ≠ (2:ℕ)) (congrArg Fin.val H)
  obtain ⟨c,hc',hL⟩ := Root.lower h3 hij hik hjk hc hp
  refine ⟨c/6,1,by positivity,zero_lt_one,fun _ => rfl,?_⟩
  intro β hβ t ht e u heu ν hν hg
  obtain ⟨hs,hw,_⟩ := Orthogonal.transfer hN hij hβ.2.1 ht.1 e u heu ν hν hg
  refine ⟨hs,le_trans ?_ hw⟩
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hL β hβ t ht) (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility
end
