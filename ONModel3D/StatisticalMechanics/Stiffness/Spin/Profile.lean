module

public import ONModel3D.StatisticalMechanics.Stiffness.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.SharpProfile

/-! The spectral density of a normalized scalar observable as a function of
three positive angles. It is monotone in each angle with an inverse-square
comparison, and a face diagonal merges two small angles at bounded cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spin

open MeasureTheory Set Real
open QuantumFieldTheory.SpinField.Critical QuantumFieldTheory.SpinField.OrderedPhase.Spectral

/-- Positive angles inside the period cube. -/
def octant : Set Momentum := {a | ∀ i, a i ∈ Ioc 0 π}

/-- Comparison properties of a density on the positive octant. -/
structure Profile (f : Momentum → ℝ) (B : ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ f a
  compare : ∀ a ∈ octant, ∀ b ∈ octant, f a ≤ f b * ∏ i, max 1 (b i / a i) ^ 2
  bound : ∀ a ∈ octant, ∀ t ∈ Ioc (0:ℝ) 1, (∃ i, t ≤ a i) → f a ≤ B / t ^ 2
  merge : ∀ a : Momentum, (∀ i, a i ∈ Ioc (0:ℝ) 1) → ∀ i j, i ≠ j → a i + a j ≤ 1 →
    ∀ d, 0 < d → d < a i → d < a j →
      f (Function.update (Function.update a i (a i + a j - d)) j d) ≤ f a + B

theorem Profile.antitone {f : Momentum → ℝ} {B : ℝ} (h : Profile f B) {a b : Momentum}
    (ha : a ∈ octant) (hb : b ∈ octant) (hab : ∀ i, b i ≤ a i) : f a ≤ f b := by
  refine (h.compare a ha b hb).trans_eq ?_
  rw [Finset.prod_eq_one,mul_one]
  intro i _
  rw [max_eq_left ((div_le_one (ha i).1).mpr (hab i)),one_pow]

variable {ρ : ProbabilityMeasure FrequencyTorus} {F : FrequencyTorus → ℝ}

theorem angleNorm_octant {a : Momentum} (ha : a ∈ octant) (i : Fin 3) :
    angleNorm (toFrequency a i) = a i := by
  change angleNorm (toPhase (a i)) = a i
  rw [angleNorm_toPhase (abs_le.mpr ⟨by linarith [(ha i).1,pi_pos],(ha i).2⟩),
    abs_of_pos (ha i).1]

theorem offAxes_octant {a : Momentum} (ha : a ∈ octant) : toFrequency a ∈ offAxes := by
  intro i h
  have hi := angleNorm_octant ha i
  rw [h] at hi
  have := (ha i).1
  simp only [angleNorm,norm_zero,mul_zero] at hi
  linarith

private theorem exists_perm (i j : Fin 3) (h : i ≠ j) :
    ∃ e : Equiv.Perm (Fin 3), e 0 = i ∧ e 1 = j := by
  revert i j
  decide

private theorem toFrequency_perm (e : Equiv.Perm (Fin 3)) (a : Momentum) :
    toFrequency a = phaseTriple e (a (e 0)) (a (e 1)) (a (e 2)) := by
  apply frequency_ext e <;> simp [phaseTriple,toFrequency]

/-- Reflection positivity in coordinate and face-diagonal planes gives the
comparison properties of the continuous density. -/
theorem profile_of_regular (h : RegularSpectrum ρ F) (ho : DiagonalOrder F) :
    ∃ B, 0 ≤ B ∧ Profile (fun a => F (toFrequency a)) B := by
  have hp := ho.profile h
  have h1 : (1:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨zero_lt_one,le_rfl⟩
  refine ⟨axisSup F 1,hp.nonneg 1 h1,fun a => h.nonneg _,?_,?_,?_⟩
  · intro a ha b hb
    refine (h.compare (offAxes_octant ha) (offAxes_octant hb)).trans_eq ?_
    simp only [frequencyRatio,angleRatio,angleNorm_octant ha,angleNorm_octant hb]
  · rintro a ha t ht ⟨i,hi⟩
    refine (hp.upper _ (offAxes_octant ha) t ht ⟨i,by rwa [angleNorm_octant ha]⟩).trans ?_
    rw [le_div_iff₀ (pow_pos ht.1 2),mul_comm]
    simpa using hp.weighted ht h1 ht.2
  · intro a ha i j hij hs d hd hi hj
    obtain ⟨e,rfl,rfl⟩ := exists_perm i j hij
    have hm := ho.merge h e (ha (e 2)) hs hd hi hj
    rw [toFrequency_perm e a,toFrequency_perm e (Function.update _ _ _)]
    simp only [Function.update_apply,e.injective.eq_iff]
    norm_num [Fin.ext_iff]
    refine hm.trans (add_le_add_right ?_ _)
    exact hp.upper _ (phaseTriple_alias_offAxes e (ha _) (ha _) (ha _)) 1 h1
      ⟨e 0,one_le_alias_angle e (ha _) _ _⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spin
end
