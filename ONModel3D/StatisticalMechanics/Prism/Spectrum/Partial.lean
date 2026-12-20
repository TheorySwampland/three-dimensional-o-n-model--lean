module

public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Split

/-! Partial integration on the insertion window in ising-ii/prism/layer.md,
lines 31–47. The unobserved coordinates remain available as a continuous
test on the complementary section. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum

open MeasureTheory

variable {N : ℕ+} {S B : Finset Site}

private def assemble (S B : Finset Site) :
    C(Pattern N S × Pattern N (B \ S), Pattern N B) :=
  ⟨fun p i => if hi : i.val ∈ S then p.1 ⟨i.val, hi⟩
    else p.2 ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩, by
    apply continuous_pi
    intro i
    by_cases hi : i.val ∈ S
    · simp only [dite_eq_left hi]
      exact (continuous_apply _).comp continuous_fst
    · simp only [dite_eq_right hi]
      exact (continuous_apply _).comp continuous_snd⟩

private theorem assemble_cut (h : S ⊆ B) (x : Pattern N B) :
    assemble S B (cut h x, cut Finset.sdiff_subset x) = x := by
  funext i
  simp only [assemble, ContinuousMap.coe_mk]
  split <;> rfl

def contract (_h : S ⊆ B) (β : ℝ) (a : C(Pattern N S, ℝ)) (F : C(Pattern N B, ℝ)) :
    C(Pattern N (B \ S), ℝ) :=
  ⟨fun z => ∫ x, F (assemble S B (x, z)) * transform N S β a x ∂reference N S, by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := reference N S)
        (f := fun z x => F (assemble S B (x, z)) * transform N S β a x)
        ((F.continuous.comp ((assemble S B).continuous.comp continuous_swap)).mul
          ((transform N S β a).continuous.comp continuous_snd)) isCompact_univ⟩

theorem integral_contract (h : S ⊆ B) (β : ℝ) (a : C(Pattern N S, ℝ)) (F : C(Pattern N B, ℝ))
    (g : C(Pattern N (B \ S), ℝ)) :
    (∫ x, F x * (transform N S β a (cut h x) * g (cut Finset.sdiff_subset x))
      ∂reference N B) =
      ∫ z, contract h β a F z * g z ∂reference N (B \ S) := by
  let G (p : Pattern N S × Pattern N (B \ S)) :=
    F (assemble S B p) * (transform N S β a p.1 * g p.2)
  have hc : Continuous G :=
    (F.continuous.comp (assemble S B).continuous).mul
      (((transform N S β a).continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd))
  refine Eq.trans ?_ ((integral_cut_pair h G).trans ((integral_prod_symm G
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).trans ?_))
  · simp only [G, assemble_cut h]
  · apply integral_congr_ae
    filter_upwards with z
    simp only [G, ← mul_assoc, integral_mul_const]
    rfl

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum
end
end
