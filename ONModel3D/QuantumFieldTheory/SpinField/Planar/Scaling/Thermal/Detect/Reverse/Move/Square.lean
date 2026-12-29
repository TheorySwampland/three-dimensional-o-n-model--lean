module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Move.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Move.Pack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door.Flat

/-! Reflection costs for a separated family of flat bond sets, with one
constant for all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Move

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Reverse
open Stress.Fixed.Construction.Reverse.Move
open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState shift translate)
open scoped Topology

variable {β : ℝ}

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open WallGate

variable {K : Type} [Fintype K] {D : K → Finset LatticeBond}
    {A : K → Finset Site} {L J n m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {f : Observable}

theorem word_continuous (ν : ProbabilityMeasure (SpinConfiguration 2))
    (D : K → Finset LatticeBond) : Continuous (word β ν D) :=
  continuous_finsetProd _ fun k _ => Door.continuous_factor ν (D k)

theorem word_nonneg (ν : ProbabilityMeasure (SpinConfiguration 2))
    (D : K → Finset LatticeBond) (σ : SpinConfiguration 2) : 0 ≤ word β ν D σ :=
  Finset.prod_nonneg fun _ _ => (Door.factor_pos ν _ σ).le

theorem Pack.depends_word (hp : Pack L J n m D A) (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    DependsOn (word β ν D) (support A) := by
  intro σ τ h
  refine Finset.prod_congr rfl fun k _ => ?_
  exact Door.factor_depends ν (hp.endpoints k) fun x hx => h _ (Set.mem_iUnion.mpr ⟨k,hx⟩)

theorem Pack.local_word (hp : Pack L J n m D A) (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    IsLocalL2 ν.toMeasure (support A) (word β ν D) := by
  have hc := word_continuous (β := β) ν D
  obtain ⟨C,hC⟩ := (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous hc
  exact ⟨hc.measurable,MemLp.of_bound hc.aestronglyMeasurable C (ae_of_all _ hC),
    Pack.depends_word hp ν⟩

theorem Pack.local_test (hp : Pack L J n m D A) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hf : Test n f) : IsLocalL2 ν.toMeasure ((box n : Set Site) ∪ support A) (f * word β ν D) := by
  have hc := word_continuous (β := β) ν D
  have hm := hf.measurable.mul hc.measurable
  obtain ⟨C,hC⟩ := (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous hc
  refine ⟨hm,MemLp.of_bound hm.aestronglyMeasurable C (ae_of_all _ ?_),?_⟩
  · intro σ
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (f σ), abs_of_nonneg (hf.range σ).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf.range σ).2).trans (hC σ)
  · intro σ τ h
    exact congrArg₂ (· * ·) (hf.support fun x hx => h _ (.inl hx))
      (Pack.depends_word hp ν fun x hx => h _ (.inr hx))

theorem reflect_bound (ht : Current.BoundedTwist)
    (K : Type) [Fintype K] (L J R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
      ∀ n m : ℕ, 64 ≤ m → m ≤ n →
      ∀ (D : K → Finset LatticeBond) (A : K → Finset Site), Pack L J n m D A →
      ∀ N : Normal, Cubic N → ∀ h : ℤ, |h| ≤ ((R*n:ℕ):ℤ) →
        ((∀ k, ∀ x ∈ A k, h + m ≤ N.ht x) ∨ (∀ k, ∀ x ∈ A k, N.ht x ≤ h - m)) →
        Transfer.reflect N ν.toMeasure h (word β ν D) (word β ν D) ≤
          Real.exp (C * ((n:ℝ) / m)^2) := by
  obtain ⟨C,hC,hb⟩ := Door.factors_flat ht (K ⊕ K) (L+R) J
  refine ⟨C,hC,?_⟩
  intro β ν hν n m hm hmn D A hp N hc h hh hs
  have hd := hp.copies hc hh hs
  refine le_trans (le_of_eq ?_) (hb β ν hν m n hm hmn _ _ hd.endpoints hd.inside hd.flat hd.apart)
  exact integral_congr_ae (ae_of_all _ fun σ => (word_copy hν D hc h σ).symm)

theorem reflect_test_le (ν : ProbabilityMeasure (SpinConfiguration 2)) (hf : Test n f)
    (D : K → Finset LatticeBond) (N : Normal) (h : ℤ) :
    Transfer.reflect N ν.toMeasure h (f * word β ν D) (f * word β ν D) ≤
      Transfer.reflect N ν.toMeasure h (word β ν D) (word β ν D) := by
  have hc := word_continuous (β := β) ν D
  have hr := hc.comp (show Continuous (fun σ : SpinConfiguration 2 => σ ∘ N.mirror h) from
    continuous_pi fun x => continuous_apply _)
  refine integral_mono_of_nonneg (ae_of_all _ fun σ => ?_)
    ((hc.mul hr).integrable_of_hasCompactSupport (.of_compactSpace _)) (ae_of_all _ fun σ => ?_)
  · exact mul_nonneg (mul_nonneg (hf.range σ).1 (word_nonneg _ _ _))
      (mul_nonneg (hf.range _).1 (word_nonneg _ _ _))
  · exact mul_le_mul (mul_le_of_le_one_left (word_nonneg _ _ _) (hf.range _).2)
      (mul_le_of_le_one_left (word_nonneg _ _ _) (hf.range _).2)
      (mul_nonneg (hf.range _).1 (word_nonneg _ _ _)) (word_nonneg _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Move
end
