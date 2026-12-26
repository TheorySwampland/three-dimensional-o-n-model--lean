module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Identity
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Cumulant
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Mean
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Bound

/-! Inserting a fixed test as one additional label turns the expectation of an
Appell table against the test into an ordinary cumulant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset MeasureTheory Cumulant Table.Partition Table.Partition.Series

variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [DecidableEq ι]
  {Z : Ω → ℝ}

/-- Attach the fixed reading at the optional label. -/
def family (Z : Ω → ℝ) (X : ι → Ω → ℝ) (i : Option ι) : Ω → ℝ := i.elim Z X

theorem pull_inverse (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ) (X : ι → Ω → ℝ) :
    pull .some (inver (Cumulant.mixed μ (family Z X))) = expo (-cumul (state μ) X) := by
  let G := Cumulant.mixed μ (family Z X)
  have h₁ : pull .some (unital G) = moment (state μ) X := by
    ext B
    by_cases hb : B = ∅
    · simp [hb,pull,moment,state,unital_empty]
    rw [pull,unital_nonempty _ (by simpa using hb)]
    simp [G,Cumulant.mixed,moment,family,state]
  have h₂ : pull (.some : ι ↪ Option ι) (1 : Series (Option ι) ℝ) = 1 := by
    ext B
    simp [pull,Series.one_apply]
  have hi := congrArg (pull (.some : ι ↪ Option ι)) (inver_mul G)
  rw [pull_mul,h₁,h₂] at hi
  have hs : state μ (fun _ => 1) = 1 := by simp [state]
  have he := expo_neg_mul (cumul (state μ) X)
  rw [expo_cumulant hs] at he
  exact left_inv_eq_right_inv hi ((mul_comm _ _).trans he)

omit [IsProbabilityMeasure μ] in
theorem slot_moment (Z : Ω → ℝ) (X : ι → Ω → ℝ) :
    pull .some (slot none (Cumulant.mixed μ (family Z X))) =
      moment (fun F => ∫ ω, Z ω * F ω ∂μ) X := by
  ext B
  have hn : none ∉ B.map (.some : ι ↪ Option ι) := by simp
  rw [pull,slot_apply _ hn,Cumulant.mixed_apply]
  simp [prod_insert hn, family,moment]

variable [Fintype ι]

def block (ι : Type) [Fintype ι] [DecidableEq ι] : Finset (Option ι) :=
  insert none ((univ : Finset ι).map .some)

theorem expectation_appell {V : Type} {Q : V → Ω → ℝ} (x : ι → V)
    (hZ : Tame Z) (hQ : ∀ i, Tame (Q (x i))) :
    (∫ ω, Z ω * Tensor.appell (state μ) Q x ω ∂μ) =
      cum μ (family Z (fun i => Q (x i))) (block ι) := by
  let X := fun i => Q (x i)
  have hl : Linear (fun F => ∫ ω, Z ω * F ω ∂μ) X := by
    have h := linear_integral (μ := μ) (w := Z) (f := X) (fun S =>
      (hZ.mul (Tame.prod S fun i _ => hQ i)).integrable) 1
    simpa using h
  have hv (ω) : Tensor.appell (state μ) Q x ω = wick (cumul (state μ) X) (fun i => X i ω) univ :=
    corrected_eq _ _ _
  simp only [hv]
  have hn : none ∉ (univ : Finset ι).map (.some : ι ↪ Option ι) := by simp
  have he := slot_loga (Cumulant.mixed μ (family Z X)) hn
  refine (mean_wick hl (cumul (state μ) X) univ).trans (Eq.trans ?_ he.symm)
  have h := congrFun (pull_mul (.some : ι ↪ Option ι) (slot none (Cumulant.mixed μ (family Z X)))
    (inver (Cumulant.mixed μ (family Z X)))) univ
  rw [pull_inverse,slot_moment] at h
  exact h.symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
