module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Fold.Cauchy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Fold.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Move.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Product

/-! The endpoint Cauchy estimate in a row. One test is kept on the
original side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Fold

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Reverse
open Stress.Fixed.Construction.Reverse.Fold
open Critical Filter NonGaussian MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram WallGate Move
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {f : Observable}
  {K T : Type} {L J n m k d : ℕ} {i : Fin 3} {v : Site}

namespace Family

variable [Fintype T]

theorem value_doubled (P : Family T) (hν : Row β ν)
    (i : Fin 3) (t : ℤ) (σ : SpinConfiguration 2) :
    Family.value β (P.doubled i t) ν σ =
      Family.value β P ν σ * Family.value β P ν (σ ∘ (Normal.axis i).mirror t) :=
  Move.word_copy hν P.bonds (cubic_axis i) t σ

theorem reflected_mean_le (P : Family T) (hν : Row β ν)
    (hf : Test n f) (i : Fin 3) (t : ℤ) :
    Transfer.reflect (Normal.axis i) ν.toMeasure t (f * Family.value β P ν) (f * Family.value β P
        ν) ≤
      Family.mean β (P.doubled i t) ν f := by
  refine integral_mono_of_nonneg (ae_of_all _ fun σ => ?_)
    (hf.integrable_mul ν (Move.word_continuous ν (P.doubled i t).bonds)) (ae_of_all _ fun σ => ?_)
  · exact mul_nonneg (mul_nonneg (hf.range _).1 (Move.word_nonneg _ _ _))
      (mul_nonneg (hf.range _).1 (Move.word_nonneg _ _ _))
  · let τ := σ ∘ (Normal.axis i).mirror t
    change f σ * Family.value β P ν σ * (f τ * Family.value β P ν τ) ≤
        f σ * Family.value β (P.doubled i t) ν σ
    rw [value_doubled _ hν]
    conv_rhs => rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (Move.word_nonneg ν P.bonds τ) (hf.range τ).2)
      (mul_nonneg (hf.range σ).1 (Move.word_nonneg ν P.bonds σ))

theorem mean_nonneg (P : Family T) (ν : ProbabilityMeasure (SpinConfiguration 2)) (hf : Test n f) :
    0 ≤ Family.mean β P ν f :=
  integral_nonneg fun σ => mul_nonneg (hf.range σ).1 (Move.word_nonneg _ _ _)

variable [Fintype K]

theorem cauchy (hν : Row β ν) (hf : Test n f)
    {P : Family K} {Q : Family T} (hP : P.Good L n m) (hQ : Q.Good J n m)
    (t : ℤ) (hleft : ∀ a, ∀ x ∈ P.sites a, (Normal.axis i).ht x ≤ t)
    (hright : ∀ b, ∀ x ∈ Q.sites b, t ≤ (Normal.axis i).ht x)
    (hbox : ∀ x ∈ box n, t ≤ (Normal.axis i).ht x)
    {M : ℝ} (hM : Transfer.reflect (Normal.axis i) ν.toMeasure t (Family.value β P ν)
        (Family.value β P ν) ≤ M) :
    (∫ σ, Family.value β P ν σ * (f * Family.value β Q ν) σ ∂ν.toMeasure)^2 ≤
        M * Family.mean β (Q.doubled i t) ν f := by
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
  have hs := Dipole.Reflection.scalar_sq_le hν.reflected (Normal.axis i)
    (le_refl t) (finite_support _) hp ((box n).finite_toSet.union (finite_support _)) hq
    (Move.Pack.local_word (β := β) hP ν) (Move.Pack.local_test (β := β) hQ ν hf)
  have h0 := Dipole.Reflection.scalar_nonneg hν.reflected (Normal.axis i)
    ((box n).finite_toSet.union (finite_support _)) (.inr hq) (Move.Pack.local_test (β := β) hQ ν
        hf)
  have hM' := (Dipole.Reflection.scalar_nonneg hν.reflected (Normal.axis i)
    (finite_support _) (.inl hp) (Move.Pack.local_word hP ν)).trans hM
  exact hs.trans (mul_le_mul hM (Family.reflected_mean_le Q hν hf i t) h0 hM')

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Fold
end
