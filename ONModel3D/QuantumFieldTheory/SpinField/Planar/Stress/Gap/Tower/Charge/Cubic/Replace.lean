module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Cubic.Difference

/-! # Simultaneous replacement in a separated product -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ} {m : ℕ}
    {U V : Fin m → PointSource n} {i : Fin m} {p : Fin m → ℝ}
    {y : Config 2 m} {x : ℕ → Fin m → Site}


theorem replace (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : ∀ j, (U j).Degree (p j))
    (hz : ∀ i, ((U i).sub (V i)).Null)
    (hy : Function.Injective y)
    (hx : Tendsto (fun j => position (mesh (n j)) ∘ x j) atTop (𝓝 y)) :
    Tendsto (fun j => PointSource.reading ν U id j (x j) - PointSource.reading ν V id j (x j)) atTop (𝓝 0) := by
  classical
  have hd' (i) : (V i).Degree (p i) := by
    refine (PointSource.degree_congr ?_).mp ((hd i).sub ((hz i).degree _))
    funext j
    simp only [PointSource.sub,sub_sub_cancel]
  let T (s : Finset (Fin m)) (i : Fin m) := if i ∈ s then V i else U i
  have hs (s : Finset (Fin m)) (i) : (T s i).Degree (p i) := by
    unfold T
    split
    · exact hd' i
    exact hd i
  have h (s : Finset (Fin m)) :
      Tendsto (fun j => PointSource.reading ν U id j (x j) - PointSource.reading ν (T s) id j (x j))
        atTop (𝓝 0) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show T ∅ = U by funext i; simp [T]]
      simp
    | @insert i s hi ih =>
      have he (j) (hj : j ≠ i) : T s j = T (insert i s) j := by simp [T,hj]
      have hn' : ((T s i).sub (T (insert i s) i)).Null := by
        simpa [T,hi] using hz i
      have ht := ih.add (replace_at hν ht hn (hs s) he hn' hy hx)
      simpa only [sub_add_sub_cancel,add_zero] using ht
  simpa only [show T Finset.univ = V by funext j; simp [T]] using h Finset.univ

theorem reading_smul (ν : ProbabilityMeasure (SpinConfiguration 2))
    (j : ℕ) (q : Fin m → Site) (b : Fin m → ℝ)
    (he : ∀ i, (V i).X j = b i • (U i).X j) :
    PointSource.reading ν V id j q =
      (∏ i, b i) * PointSource.reading ν U id j q := by
  simp only [PointSource.reading,id_eq,Transfer.productWord,he,Pi.smul_apply,smul_eq_mul,
    Finset.prod_mul_distrib,integral_const_mul]

theorem replace_smul (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : ∀ j, (U j).Degree (p j))
    (hz : ∀ i, ((U i).sub (V i)).Null)
    {W : Fin m → PointSource n} (b : Fin m → ℕ → ℝ)
    (he : ∀ i j, (V i).X j = b i j • (W i).X j)
    (hy : Function.Injective y)
    (hx : Tendsto (fun j => position (mesh (n j)) ∘ x j) atTop (𝓝 y)) :
    Tendsto (fun j => PointSource.reading ν U id j (x j) -
      (∏ i, b i j) * PointSource.reading ν W id j (x j)) atTop (𝓝 0) := by
  refine (replace hν ht hn hd hz hy hx).congr fun j => ?_
  rw [reading_smul ν j (x j) (fun i => b i j) (fun i => he i j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
