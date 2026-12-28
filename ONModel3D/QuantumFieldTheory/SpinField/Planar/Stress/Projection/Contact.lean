module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Smear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Slice

/-!
# Contact with no magnetic windows or an odd number of windows

The finite-width split ignores coincidence sets of zero measure.
Both the lattice observable and the continuum insertion vanish on these
orders, even if all magnetic supports meet the stress test.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.CFT
open Filter MeasureTheory
open scoped Topology

variable {μ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2} {n : ℕ}
    {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ} {T : Insertion}

theorem IsConformalStressTensor.splitDensity_odd (h : IsConformalStressTensor μ K Δ B G T)
    (ho : OrthogonalLaw μ) (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K)
    (f : Fin n → SpinTest 2) (hn : Odd n) (A : Point 2 → Tensor) {r : ℝ} (hr : 0 < r) :
    splitDensity G Δ B f A r =ᵐ[volume] 0 := by
  have hp : ∀ᵐ p : Point 2 × Config 2 n, ∀ k : Fin 3, ∀ s : Bool,
      Function.Injective (Insertion.pairConfig (r • faceDirection k s) p) :=
    eventually_all.mpr fun k => eventually_all.mpr fun s =>
      Insertion.ae_pairConfig (smul_ne_zero hr.ne' (faceDirection_ne_zero k s)) n
  filter_upwards [hp] with p hP
  apply Finset.sum_eq_zero
  intro l _
  apply mul_eq_zero_of_left
  unfold splitStress
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun s _ => ?_
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun i _ => ?_
  have he := (h.magnetization (n + 2) (Fin.cons i (Fin.cons i l)) _ (hP k s)).trans
    (Color.kernel_odd ho hm hk _ (hn.add_even even_two) _ (hP k s))
  rw [Fin.comp_cons, Fin.comp_cons] at he
  exact he

theorem IsConformalStressTensor.insertion_odd (h : IsConformalStressTensor μ K Δ B G T)
    (ho : OrthogonalLaw μ) (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K)
    (f : Fin n → SpinTest 2) (hn : Odd n) (hf : ∀ i, HasCompactSupport ⇑(f i))
    {A : Point 2 → Tensor} (hA : IsWindow A) : T n f A = 0 := by
  refine tendsto_nhds_unique (h.insertion.limit n f hf A hA).2 (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact ((integral_congr_ae (h.splitDensity_odd ho hm hk f hn A hr)).trans
    (integral_zero _ _)).symm

namespace Fixed

open NonGaussian Scaling QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {W : JointDistribution 2 (Fin 2)}

/-- In the common conformal unit the only nonautomatic contact limits
are those with at least two magnetic windows and even magnetic order. -/
theorem contact_iff_positive_even (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hc : IsConformalScalingLimit ν S z μ M W K Δ) (ht : IsConformalStressTensor μ K Δ B G T)
    (D : Calibration) (a : ℕ → Spacing) :
    Contact ν S Δ B z D T a ↔
    ∀ V : Part → Width, (∀ c, Fits D a (V c)) →
      ∀ n : ℕ, 0 < n → Even n → ∀ f : Fin n → SpinTest 2,
        (∀ i, HasCompactSupport ⇑(f i)) → ∀ A : Point 2 → Tensor, IsWindow A →
          Tendsto (fun k => smeared ν S Δ B z D (a k) k V f A) atTop (𝓝 (T n f A)) := by
  refine ⟨fun h V hV n _ _ => h V hV n, ?_⟩
  intro h V hV n f hf A hA
  by_cases hn : n = 0
  · subst n
    simp only [ht.insertion_empty hc.normalization f hA,
      smeared_empty hν S Δ B z D _ _ V f A hA.2.1]
    exact tendsto_const_nhds
  rcases Nat.even_or_odd n with he | ho
  · exact h V hV n (Nat.pos_of_ne_zero hn) he f hf A hA
  · simp only [ht.insertion_odd hc.internal hc.reconstruction.1 hc.separated f ho hf hA,
      smeared_odd hν hS Δ B z D _ _ V f ho A]
    exact tendsto_const_nhds

end Fixed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
