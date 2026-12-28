module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Nested
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-! Pure spin configurations on the lattice. The mixed moment in the
original positive unit is exactly the total mass of the corresponding
weighted word, with no separation or distinctness assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open QFTInfra.Field.CorrelationFunction
open Critical.Interaction (Kernel)

namespace ContactGrid

variable {n : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {a : ℕ → Spacing}
    {f : Fin n → RealTest} {b : Spacing}

/-- Product of real magnetic windows, before multiplication by a cutoff. -/
def magneticWeight (f : Fin n → RealTest) (y : Config 2 n) : ℝ := ∏ i, f i (y i)

theorem continuous_magneticWeight (f : Fin n → RealTest) : Continuous (magneticWeight f) :=
  continuous_finsetProd _ fun i _ => (f i).continuous.comp (continuous_apply i)

theorem compact_magneticWeight (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    HasCompactSupport (magneticWeight f) := by
  have hc := isCompact_pi_infinite (s := fun i => tsupport ⇑(f i)) hf
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  refine closure_minimal ?_ hc.isClosed
  intro y hy i
  exact subset_tsupport _ (Function.mem_support.mpr
    (Finset.prod_ne_zero_iff.mp (Function.mem_support.mp hy) i (Finset.mem_univ _)))

/-- The magnetic moment at the prescribed sites, including the magnetic unit. -/
def spinKernel (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (b : Spacing) (l : Fin n → Fin 2) (x : Fin n → Site) : ℝ :=
  ∫ σ, spinWord z b l x σ ∂ν.toMeasure

/-- A magnetic moment with a general weight coupling all the centers. -/
def spinGrid (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (b : Spacing) (l : Fin n → Fin 2) (f : Fin n → RealTest) (m : Config 2 n → ℝ) : ℝ :=
  gridSum b (fun y => m y * magneticWeight f y) (spinKernel ν z b l)

theorem spinGrid_finite (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (l : Fin n → Fin 2) (m : Config 2 n → ℝ)
    {Y : Fin n → Finset Site} (hy : ∀ i y, y ∉ Y i → f i (position b y) = 0) :
    spinGrid ν z b l f m = ∑ y ∈ Fintype.piFinset Y, b.val ^ (3*n) *
      (m (position b ∘ y) * magneticWeight f (position b ∘ y) * spinKernel ν z b l y) := by
  refine tsum_eq_sum fun y h => ?_
  have h' : ¬∀ i, y i ∈ Y i := fun hu => h (Fintype.mem_piFinset.mpr hu)
  obtain ⟨i, hi⟩ := not_forall.mp h'
  have hz : magneticWeight f (position b ∘ y) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (hy i _ hi)
  simp only [hz, mul_zero, zero_mul]

private theorem spin_evaluation (hS : IsRawField S) (z : Spacing → Spacing) (i : Fin 2)
    {g : RealTest} {s : Finset Site} (hs : ∀ y ∉ s, g (position b y) = 0)
    (σ : SpinConfiguration 2) :
    ((z b).val • S b σ) (componentTest i g) =
      ∑ y ∈ s, b.val ^ 3 * (g (position b y) * ((z b).val * (σ y).val i)) := by
  have ht : HasSum (fun y => b.val ^ 3 * (g (position b y) * ((z b).val * (σ y).val i)))
      (((z b).val • S b σ) (componentTest i g)) := by
    apply (((lattice_scaled hS z) b).2 σ (componentTest i g)).congr_fun
    intro y
    unfold position
    rw [inner_componentTest (N := 2) i g (fun j => b.val * (y j : ℝ)) (σ y).val]
    ring
  exact ht.unique (hasSum_sum_of_ne_finset_zero fun y hy => by rw [hs y hy, zero_mul, mul_zero])

theorem magnetic_moment (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing)
    (l : Fin n → Fin 2) (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    mixedMoment (law ν S z b) (fun i => componentTest (l i) (f i)) =
      spinGrid ν z b l f (fun _ => 1) := by
  classical
  let Y := fun i => (finite_position_support b (hf i)).toFinset
  have hy (i y) (h : y ∉ Y i) : f i (position b y) = 0 := by
    by_contra hn
    exact h ((finite_position_support b (hf i)).mem_toFinset.mpr hn)
  have he (σ : SpinConfiguration 2) :
      ∏ i, ((z b).val • S b σ) (componentTest (l i) (f i)) =
        ∑ y ∈ Fintype.piFinset Y, (b.val ^ (3*n) * magneticWeight f (position b ∘ y)) *
          spinWord z b l y σ := by
    simp only [spin_evaluation hS z _ (hy _), Finset.prod_univ_sum, Finset.prod_mul_distrib,
      Fin.prod_const, spinWord, magneticWeight, Function.comp_apply, pow_mul, mul_assoc]
  rw [law, (lattice_scaled hS z).mixedMoment_map, spinGrid_finite ν z l _ hy]
  simp only [he]
  rw [integral_finsetSum _ (fun y _ => ((spinWord_bounded z b l y).integrable ν).const_mul _)]
  simp only [integral_const_mul, one_mul, spinKernel, mul_assoc]

theorem tendsto_spinGrid (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (ha : Vanishing a) (l : Fin n → Fin 2) (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    Tendsto (fun k => spinGrid ν z (a k) l f (fun _ => 1)) atTop
      (𝓝 (∫ y, K n l y * magneticWeight f y)) := by
  have ht := ((h.convergence.2 n (fun i => componentTest (l i) (f i))).2.2).comp
    (NonGaussian.Ratio.tendsto_atBot_of_vanishing ha)
  rw [(h.moments n l f hf).2] at ht
  exact ht.congr fun k => magnetic_moment ν hS z (a k) l hf

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
