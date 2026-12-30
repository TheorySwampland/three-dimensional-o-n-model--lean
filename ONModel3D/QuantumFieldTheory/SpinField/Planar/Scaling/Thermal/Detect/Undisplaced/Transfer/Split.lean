module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.SplitTV
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Amount.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Amount.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Control

/-! The cost of splitting a table in total variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

variable {β : ℝ}

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ)
    {ω : Sample} {k : Nets.Label} {E : ℝ}

variable {ν r} {S T : Finset Nets.Label} {s : ↥S} {t : ↥T} {e : ↥T ↪ ↥S}
    {inner : Bool} {u : Nets.Label}

theorem layer_error_tv (hν : Row β ν) (hc : N.Comparable)
    (p : Part) (hS : S ⊆ N.enlarged ω k) (hT : T ⊆ N.enlarged ω k)
    (h : Trim (N.row W ν r ω k S s) (N.row W ν r ω k T t) e (N.depth k.1))
    (he : ∀ j, (e j).val = j.val)
    (hs : ∀ {n : ℕ} (q : Fin n → ↥T),
      Grid.Included (N.row W ν r ω k T t) (N.depth k.1) n q →
        N.Separated r ω (!k.1) u inner S T q)
    (hb : N.meanTV W ν r ω k T (N.zone r ω u inner) (N.zone r ω u (!inner)) ≤ E) :
    (∫ η, N.layerError W ν p r ω k (!k.1) S s T t η ∂Height.law.toMeasure) ≤
      meanScale N.k W (N.depth k.1) E := by
  have h₁ (η) := (Nets.layer_regular N) W r ω k (!k.1) S s hν hc η
  have h₂ (n : ℕ) : Trim.MeanClose Height.law.toMeasure
      (N.layerRow W ν r ω k (!k.1) S s)
      (N.layerRow W ν r ω k (!k.1) T t) e ν (N.depth k.1) n E := by
    rintro q ⟨η, hq⟩
    have hu := hs q hq
    exact N.removal_variation_tv W ν r ω k (!k.1) S T s t e he q hu.measured hu.extra hb
  have h₃ := Trim.short_mean Height.law.toMeasure p
    (T := N.layerRow W ν r ω k (!k.1) S s)
    (U := N.layerRow W ν r ω k (!k.1) T t)
    (fun η => N.profile_trim W (!k.1) (Height.level N.k N.D η) h he)
    (N.layer_plan W ν r ω k (!k.1) S s (N.depth k.1))
    (N.layer_plan W ν r ω k (!k.1) T t (N.depth k.1))
    (rate_pos W N.k) (budget_one W N.k)
    (fun η => (h₁ η).signal ν (Or.inl rfl)) (fun η => (h₁ η).velocity)
    (fun η => (h₁ η).center) (N.depth_one _) (h₂ 2) (h₂ 3)
  have hp := scalePrice_pos N.k
  refine h₃.trans ((N.row_price hc hT (Trim.meanPrice_nonneg _ _ _
    (rate_pos W N.k) (budget_one W N.k))).trans ?_)
  exact mul_le_mul_of_nonneg_left (N.meanPrice_le W hc hS hT E) (by positivity)

theorem discrepancy_tv (hν : Row β ν) (hc : N.Comparable)
    (p : Part) (hs : N.patch ω k ⊆ S) (ht : S ⊆ N.enlarged ω k)
    (i : ↥S) (hi : i.val ∈ N.cut ω k)
    (hb : N.meanTV W ν r ω k (N.focus ω S i) (N.zone r ω i true) (N.zone r ω i false) ≤ E) :
    (∫ η, N.layerDiscrepancy W ν p r ω k (!k.1) S i η ∂Height.law.toMeasure) ≤
      meanScale N.k W (N.depth k.1) E := by
  have hw := (N.row_trim W ν r ω k S i).mono (show N.depth k.1 ≤ 100 * N.depth k.1 by
    linarith [N.depth_one k.1])
  exact (Nets.layer_error_tv N) W hν hc p ht (Finset.inter_subset_left.trans ht) hw
    (fun _ => rfl) (u := i.val) (inner := true)
    (fun _ hq => N.near_separation W ν r hs i hi hq) hb

theorem oldCost_tv (hν : Row β ν) (hc : N.Comparable)
    (p : Part) (h : N.SplitTV W ν r ω k E) (i : ↥(N.patch ω k)) :
    (∫ η, N.layerOldCost W ν p r ω k (!k.1) i η ∂Height.law.toMeasure) ≤
      2 * meanScale N.k W (N.depth k.1) E := by
  unfold layerOldCost
  have hp : N.patch ω k ⊆ N.enlarged ω k := Finset.subset_insert _ _
  by_cases hi : i.val ∈ N.cut ω k
  · simp only [ite_eq_left hi]
    rw [integral_add ((Nets.layerDiscrepancy_integrable N) W p hν hc r ω k (!k.1) _ (N.oldEntry ω k i))
      ((Nets.layerDiscrepancy_integrable N) W p hν hc r ω k (!k.1) _ i),two_mul]
    exact add_le_add
      ((Nets.discrepancy_tv N) W hν hc p hp (Finset.Subset.refl _) (N.oldEntry ω k i)
        hi (h.large _ hi))
      ((Nets.discrepancy_tv N) W hν hc p (Finset.Subset.refl _) hp i hi
        (h.patch i hi))
  · simp only [ite_eq_right hi]
    have ht := (N.far_trim W ν r ω k i hi).mono (show N.depth k.1 ≤ 100 * N.depth k.1 by
      linarith [N.depth_one k.1])
    refine le_trans ?_ (le_mul_of_one_le_left (meanScale_nonneg W _ _ _) (by norm_num))
    exact (Nets.layer_error_tv N) W hν hc p (Finset.Subset.refl _) hp ht (fun _ => rfl)
      (u := k) (inner := false) (fun _ hq => N.far_separation W ν r i hi hq) h.distant

theorem splitCost_mean_tv (hν : Row β ν) (hc : N.Comparable)
    (p : Part) (h : N.SplitTV W ν r ω k E) :
    (∫ η, N.splitCost W ν p r (replaceHeight (!k.1) ω η) k ∂Height.law.toMeasure) ≤
      splitMeanPrice N.k W * N.depth k.1 ^ 27 * Real.sqrt E := by
  let B := meanScale N.k W (N.depth k.1) E
  have hb : 0 ≤ B := meanScale_nonneg W _ _ _
  have hd : Grid.dimension ↥(N.patch ω k) ≤ patchCapacity N.k * N.depth k.1 ^ 3 :=
    N.patch_dimension hc (Finset.subset_insert k _)
  have hp : N.patch ω k ⊆ N.enlarged ω k := Finset.subset_insert _ _
  have hi := (Nets.discrepancy_tv N) W hν hc p hp (Finset.Subset.refl _)
    (N.insertEquiv ω k none) (N.cut_self ω k) (h.large _ (N.cut_self ω k))
  have hj := Finset.sum_le_card_nsmul Finset.univ _ (2 * B)
    (fun i _ => (Nets.oldCost_tv N) W hν hc p h i)
  have hf (i : ↥(N.patch ω k)) (_ : i ∈ Finset.univ) :=
    (Nets.layerOldCost_integrable N) W p hν hc r ω k (!k.1) i
  simp only [N.splitCost_replace]
  rw [integral_const_mul,integral_add
    ((Nets.layerDiscrepancy_integrable N) W p hν hc r ω k (!k.1) _ (N.insertEquiv ω k none))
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

variable {N W}

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets
end
