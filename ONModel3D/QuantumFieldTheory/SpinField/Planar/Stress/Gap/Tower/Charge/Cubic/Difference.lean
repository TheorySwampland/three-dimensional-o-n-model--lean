module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Word

/-! # Replacement of any number of null differences in a separated word -/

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


theorem difference_at (ν : ProbabilityMeasure (SpinConfiguration 2))
    (he : ∀ j, j ≠ i → U j = V j) (k : ℕ) (q : Fin m → Site) :
    PointSource.reading ν U id k q - PointSource.reading ν V id k q =
      PointSource.reading ν (Function.update U i ((U i).sub (V i))) id k q := by
  classical
  have hint (Z : Fin m → PointSource n) :
      Integrable (fun σ => ∏ j, (Z j).X k (QFTInfra.LatticeMaximalCorrelation.translate (q j) σ)) ν.toMeasure :=
    (Transfer.group_bounded (X := fun j => (Z j).X k)
      (fun j => (Z j).bounded k) q Finset.univ).integrable ν
  unfold PointSource.reading Transfer.productWord
  simp only [id_eq]
  rw [← integral_sub (hint U) (hint V)]
  apply integral_congr_ae
  filter_upwards with σ
  let f (Z : Fin m → PointSource n) (j : Fin m) := (Z j).X k (QFTInfra.LatticeMaximalCorrelation.translate (q j) σ)
  have hh (Z : Fin m → PointSource n) : (∏ j, f Z j) =
      f Z i * ∏ j ∈ Finset.univ.erase i, f Z j :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hu : (∏ j ∈ Finset.univ.erase i, f V j) = ∏ j ∈ Finset.univ.erase i, f U j := by
    exact Finset.prod_congr rfl fun j hj => by
      simp only [f,he j (Finset.mem_erase.mp hj).1]
  let W := Function.update U i ((U i).sub (V i))
  have hw : (∏ j ∈ Finset.univ.erase i, f W j) = ∏ j ∈ Finset.univ.erase i, f U j := by
    exact Finset.prod_congr rfl fun j hj => by
      simp only [f,W,Function.update_of_ne (Finset.mem_erase.mp hj).1]
  change (∏ j, f U j) - (∏ j, f V j) = ∏ j, f W j
  rw [hh U,hh V,hh W,hu,hw,← sub_mul]
  simp only [f,W,Function.update_self,PointSource.sub,Pi.sub_apply]

theorem replace_at (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : ∀ j, (U j).Degree (p j))
    (he : ∀ j, j ≠ i → U j = V j) (hz : ((U i).sub (V i)).Null)
    (hy : Function.Injective y)
    (hx : Tendsto (fun j => position (mesh (n j)) ∘ x j) atTop (𝓝 y)) :
    Tendsto (fun j => PointSource.reading ν U id j (x j) - PointSource.reading ν V id j (x j)) atTop (𝓝 0) := by
  simp_rw [difference_at ν he]
  refine PointSource.reading_zero hν ht hn (b := p) ?_ i ?_ hy hx
  · intro j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact hz.degree _
    rw [Function.update_of_ne hj]
    exact hd j
  simp only [id_eq,Function.update_self,hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
