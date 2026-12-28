module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Fold.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Move.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Product

/-!
# The endpoint Cauchy estimate

One test is retained on the original side. Only the reflected copy of
the test is discarded.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Fold

open Critical Filter NonGaussian MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram WallGate Move
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {f : Observable}
  {K T : Type} {L J n m k d : ℕ} {i : Fin 3} {v : Site}

namespace Family

def doubled (P : Family T) (i : Fin 3) (t : ℤ) : Family (T ⊕ T) :=
  ⟨copyBonds P.bonds (cubic_axis i) t, copySites P.sites (Normal.axis i) t⟩

variable [Fintype T]

theorem value_doubled (P : Family T) (hν : IsFreeBoundaryState betaChi ν)
    (i : Fin 3) (t : ℤ) (σ : SpinConfiguration 2) :
    (P.doubled i t).value ν σ =
      P.value ν σ * P.value ν (σ ∘ (Normal.axis i).mirror t) :=
  word_copy hν P.bonds (cubic_axis i) t σ

theorem reflected_mean_le (P : Family T) (hν : IsFreeBoundaryState betaChi ν)
    (hf : Test n f) (i : Fin 3) (t : ℤ) :
    Transfer.reflect (Normal.axis i) ν.toMeasure t (f * P.value ν) (f * P.value ν) ≤
      (P.doubled i t).mean ν f := by
  refine integral_mono_of_nonneg (ae_of_all _ fun σ => ?_)
    (hf.integrable_mul ν (word_continuous ν (P.doubled i t).bonds)) (ae_of_all _ fun σ => ?_)
  · exact mul_nonneg (mul_nonneg (hf.range _).1 (word_nonneg _ _ _))
      (mul_nonneg (hf.range _).1 (word_nonneg _ _ _))
  · let τ := σ ∘ (Normal.axis i).mirror t
    change f σ * P.value ν σ * (f τ * P.value ν τ) ≤ f σ * (P.doubled i t).value ν σ
    rw [value_doubled _ hν]
    conv_rhs => rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (word_nonneg ν P.bonds τ) (hf.range τ).2)
      (mul_nonneg (hf.range σ).1 (word_nonneg ν P.bonds σ))

theorem mean_nonneg (P : Family T) (ν : ProbabilityMeasure (SpinConfiguration 2)) (hf : Test n f) :
    0 ≤ P.mean ν f :=
  integral_nonneg fun σ => mul_nonneg (hf.range σ).1 (word_nonneg _ _ _)

variable [Fintype K]

theorem cauchy (hν : IsFreeBoundaryState betaChi ν) (hf : Test n f)
    {P : Family K} {Q : Family T} (hP : P.Good L n m) (hQ : Q.Good J n m)
    (t : ℤ) (hleft : ∀ a, ∀ x ∈ P.sites a, (Normal.axis i).ht x ≤ t)
    (hright : ∀ b, ∀ x ∈ Q.sites b, t ≤ (Normal.axis i).ht x)
    (hbox : ∀ x ∈ box n, t ≤ (Normal.axis i).ht x)
    {M : ℝ} (hM : Transfer.reflect (Normal.axis i) ν.toMeasure t (P.value ν) (P.value ν) ≤ M) :
    (∫ σ, P.value ν σ * (f * Q.value ν) σ ∂ν.toMeasure)^2 ≤ M * (Q.doubled i t).mean ν f := by
  have hp : Move.support P.sites ⊆ {x | (Normal.axis i).ht x ≤ t} := by
    intro x hx
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
    exact hleft a x ha
  have hq : ((box n : Set Site) ∪ Move.support Q.sites) ⊆
      {x | t ≤ (Normal.axis i).ht x} := by
    rintro x (hx|hx)
    · exact hbox x hx
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx
    exact hright b x hb
  have hs := Dipole.Reflection.scalar_sq_le (Threshold.reflected hν).1 (Normal.axis i)
    (le_refl t) (finite_support _) hp ((box n).finite_toSet.union (finite_support _)) hq
    (hP.local_word ν) (hQ.local_test ν hf)
  have h0 := Dipole.Reflection.scalar_nonneg (Threshold.reflected hν).1 (Normal.axis i)
    ((box n).finite_toSet.union (finite_support _)) (.inr hq) (hQ.local_test ν hf)
  have hM' := (Dipole.Reflection.scalar_nonneg (Threshold.reflected hν).1 (Normal.axis i)
    (finite_support _) (.inl hp) (hP.local_word ν)).trans hM
  exact hs.trans (mul_le_mul hM (Q.reflected_mean_le hν hf i t) h0 hM')

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Fold
end
