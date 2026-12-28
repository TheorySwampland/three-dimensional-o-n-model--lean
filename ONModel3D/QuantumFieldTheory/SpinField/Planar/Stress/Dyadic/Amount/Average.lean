module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Mean

/-!
# Height average of the full replacement cost

The number of affected roots and the numbers of pairs and triangles
are charged after integration over the independent complete layer.
The remaining power of the common depth includes the posterior
moment bound for the mixed derivative comparison.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r : ℕ} {ω : Sample}
    {k : Label} {E : ℝ} {S : Finset Label}

def meanScale (k : ℕ) (W : Grid.Window) (M E : ℝ) : ℝ :=
  scalePrice k * M ^ 12 * (clusterPrice k W * M ^ 12 * Real.sqrt E)

theorem meanScale_nonneg (k : ℕ) (M E : ℝ) : 0 ≤ meanScale k W M E := by
  have h₁ := scalePrice_pos k
  have h₂ := clusterPrice_pos W k
  unfold meanScale
  positivity

def splitMeanPrice (k : ℕ) (W : Grid.Window) : ℝ :=
  splitPrice k * clusterPrice k W

theorem splitMeanPrice_pos (k : ℕ) : 0 < splitMeanPrice k W :=
  mul_pos (splitPrice_pos _) (clusterPrice_pos W _)

theorem layerDiscrepancy_mean (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (hs : N.patch ω k ⊆ S) (ht : S ⊆ N.enlarged ω k)
    (i : ↥S) (hi : i.val ∈ N.cut ω k) (hE : 0 ≤ E)
    (hb : N.nearBudget W ν r ω k S i E) :
    (∫ η, N.layerDiscrepancy W ν p r ω k (!k.1) S i η ∂Height.law.toMeasure) ≤
      meanScale N.k W (N.depth k.1) E := by
  have h := (N.row_trim W ν r ω k S i).mono (show N.depth k.1 ≤ 100 * N.depth k.1 by
    linarith [N.depth_one k.1])
  exact N.layerError_mean W hν hc p ht
    (Finset.inter_subset_left.trans ht) h (fun _ => rfl)
    (u := i.val) (inner := true) (fun _ hq => N.near_separation W ν r hs i hi hq) hE hb

theorem layerOldCost_mean (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (h : N.SplitBudget W ν r ω k E) (i : ↥(N.patch ω k)) :
    (∫ η, N.layerOldCost W ν p r ω k (!k.1) i η ∂Height.law.toMeasure) ≤
      2 * meanScale N.k W (N.depth k.1) E := by
  unfold layerOldCost
  have hp : N.patch ω k ⊆ N.enlarged ω k := Finset.subset_insert _ _
  by_cases hi : i.val ∈ N.cut ω k
  · simp only [ite_eq_left hi]
    rw [integral_add (N.layerDiscrepancy_integrable W p hν hc r ω k (!k.1) _ (N.oldEntry ω k i))
      (N.layerDiscrepancy_integrable W p hν hc r ω k (!k.1) _ i),two_mul]
    exact add_le_add
      (N.layerDiscrepancy_mean W hν hc p hp (Finset.Subset.refl _) (N.oldEntry ω k i)
        hi h.nonneg (h.large _ hi))
      (N.layerDiscrepancy_mean W hν hc p (Finset.Subset.refl _) hp i hi
        h.nonneg (h.patch i hi))
  · simp only [ite_eq_right hi]
    have ht := (N.far_trim W ν r ω k i hi).mono (show N.depth k.1 ≤ 100 * N.depth k.1 by
      linarith [N.depth_one k.1])
    refine le_trans ?_ (le_mul_of_one_le_left (meanScale_nonneg W _ _ _) (by norm_num))
    exact N.layerError_mean W hν hc p (Finset.Subset.refl _) hp ht (fun _ => rfl)
      (u := k) (inner := false) (fun _ hq => N.far_separation W ν r i hi hq) h.nonneg h.distant

theorem splitCost_mean (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (h : N.SplitBudget W ν r ω k E) :
    (∫ η, N.splitCost W ν p r (replaceHeight (!k.1) ω η) k ∂Height.law.toMeasure) ≤
      splitMeanPrice N.k W * N.depth k.1 ^ 27 * Real.sqrt E := by
  let B := meanScale N.k W (N.depth k.1) E
  have hb : 0 ≤ B := meanScale_nonneg W _ _ _
  have hd : Grid.dimension ↥(N.patch ω k) ≤ patchCapacity N.k * N.depth k.1 ^ 3 :=
    N.patch_dimension hc (Finset.subset_insert k _)
  have hp : N.patch ω k ⊆ N.enlarged ω k := Finset.subset_insert _ _
  have hi := N.layerDiscrepancy_mean W hν hc p hp (Finset.Subset.refl _)
    (N.insertEquiv ω k none) (N.cut_self ω k) h.nonneg (h.large _ (N.cut_self ω k))
  have hj := Finset.sum_le_card_nsmul Finset.univ _ (2 * B)
    (fun i _ => N.layerOldCost_mean W hν hc p h i)
  have hf (i : ↥(N.patch ω k)) (_ : i ∈ Finset.univ) :=
    N.layerOldCost_integrable W p hν hc r ω k (!k.1) i
  simp only [N.splitCost_replace]
  rw [integral_const_mul,integral_add
    (N.layerDiscrepancy_integrable W p hν hc r ω k (!k.1) _ (N.insertEquiv ω k none))
    (integrable_finsetSum _ hf),integral_finsetSum _ hf]
  refine (mul_le_mul_of_nonneg_left (add_le_add hi hj) zero_le_two).trans ?_
  rw [Finset.card_univ,nsmul_eq_mul]
  refine le_trans ?_ (le_trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hb) zero_le_two) ?_)
  · simp only [Grid.dimension,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
      Nat.cast_ofNat,B]
    exact le_of_eq (by ring)
  · unfold splitMeanPrice splitPrice B meanScale
    exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
