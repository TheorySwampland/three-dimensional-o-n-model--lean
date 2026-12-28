module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Product

/-!
# Conditioning only the isolated labels

Labels with a large separation are averaged over their own cubes. All
remaining labels stay outside those cubes and enter through a pointwise
bound. They may meet each other and need no separation.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap (Compact.ApartAt)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {m : ℕ} {x : Fin m → Site}
    {q : Fin m → ℕ} {X : Fin m → Observable} {s t : Finset (Fin m)} {E : Fin m → ℝ}

/-- The selected cubes avoid each other and the supports of all other labels. -/
@[expose] def Isolated (x : Fin m → Site) (q : Fin m → ℕ) (s : Finset (Fin m)) : Prop :=
  ∀ i ∈ s, 2 ≤ q i ∧ ∀ j, i ≠ j → 10 * ((q i : ℝ) + q j) < dist (x i) (x j)

private theorem outside (hx : Isolated x q s) {i j : Fin m} (hi : i ∈ s) (hij : i ≠ j)
    {u : Site} (hu : u ∈ box (q j)) : x j + u - x i ∉ box (q i - 1) := by
  intro he
  have hb := norm_sub_le (x j + u - x i) u
  rw [show x j + u - x i - u = x j - x i by abel, ← dist_eq_norm, dist_comm] at hb
  have hm := mem_box_norm.mp (Critical.Cut.box_subset (Nat.sub_le (q i) 1) he)
  linarith only [hb, hm, (hx i hi).2 j hij, mem_box_norm.mp hu,
    Nat.cast_nonneg (α := ℝ) (q i), Nat.cast_nonneg (α := ℝ) (q j)]

private def averaged (q : Fin m → ℕ) (X : Fin m → Observable) (t : Finset (Fin m))
    (i : Fin m) : Observable :=
  if i ∈ t then gibbsAverage (box (q i - 1)) (X i) else X i

private theorem averaged_bounded (hb : ∀ i, IsBoundedObservable (X i)) (i : Fin m) :
    IsBoundedObservable (averaged q X t i) := by
  unfold averaged
  split
  · exact (hb i).gibbsAverage _
  · exact hb i

private theorem averaged_support (hx : Isolated x q s) (hst : t ⊆ s)
    (hb : ∀ i, IsBoundedObservable (X i)) (hs : ∀ i, DependsOn (X i) (box (q i) : Set Site))
    (i : Fin m) : DependsOn (averaged q X t i) (box (q i) : Set Site) := by
  unfold averaged
  split
  case isTrue hi =>
    have := (hx i (hst hi)).1
    exact (wall_dependsOn (by omega) (hb i).1 (hs i)).mono
      (Finset.coe_subset.mpr Finset.sdiff_subset)
  case isFalse => exact hs i

private theorem factor (x : Fin m → Site) (Y : Fin m → Observable) (i : Fin m)
    (Z : Observable) (σ : SpinConfiguration 2) :
    boxWord x (Function.update Y i Z) σ =
      Z (QFTInfra.Lattice.MaximalCorrelation.translate (x i) σ) *
        Transfer.group Y x (Finset.univ.erase i) σ := by
  rw [boxWord, Transfer.group, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rfl

private theorem update (hν : IsFreeBoundaryState betaChi ν) (hx : Isolated x q s)
    (hb : ∀ i, IsBoundedObservable (X i)) (hs : ∀ i, DependsOn (X i) (box (q i) : Set Site))
    {i : Fin m} (hi : i ∈ s) :
    (∫ σ, boxWord x (Function.update X i (gibbsAverage (box (q i - 1)) (X i))) σ ∂ν.toMeasure) =
      ∫ σ, boxWord x X σ ∂ν.toMeasure := by
  have hd : DependsOn (Transfer.group X x (Finset.univ.erase i))
      {u | u - x i ∉ box (q i - 1)} := by
    intro σ τ he
    refine Finset.prod_congr rfl fun j hj => hs j fun u hu => ?_
    exact he (x j + u) (outside hx hi (Finset.mem_erase.mp hj).1.symm hu)
  have h := integral_wall_mul hν (x i) (hb i) (Transfer.group_bounded hb x _) hd
  simp only [factor]
  refine h.symm.trans ?_
  simp only [← factor x X i, Function.update_eq_self]

/-- All selected labels can be averaged in succession. -/
private theorem condition (hν : IsFreeBoundaryState betaChi ν) (hx : Isolated x q s)
    (hb : ∀ i, IsBoundedObservable (X i)) (hs : ∀ i, DependsOn (X i) (box (q i) : Set Site))
    (hst : t ⊆ s) :
    (∫ σ, boxWord x (averaged q X t) σ ∂ν.toMeasure) = ∫ σ, boxWord x X σ ∂ν.toMeasure := by
  induction t using Finset.induction_on with
  | empty =>
    have he : averaged q X ∅ = X := funext fun i => by simp [averaged]
    rw [he]
  | @insert i t hi ih =>
    obtain ⟨his, hts⟩ := Finset.insert_subset_iff.mp hst
    have he : averaged q X (insert i t) =
        Function.update (averaged q X t) i
          (gibbsAverage (box (q i - 1)) (averaged q X t i)) := by
      funext j
      by_cases hij : j = i
      · subst j
        simp [averaged, hi]
      · simp [averaged, hij]
    rw [he, update hν hx (averaged_bounded hb) (averaged_support hx hts hb hs) his, ih hts]

/-- Selected labels contribute their predictions. The others contribute
their pointwise bounds. The constant per label is common to all words. -/
theorem isolated_bound (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} {x : Fin m → Site} {q : Fin m → ℕ} {X : Fin m → Observable}
      {s : Finset (Fin m)} {E : Fin m → ℝ}, Isolated x q s →
      (∀ i, IsBoundedObservable (X i)) → (∀ i, DependsOn (X i) (box (q i) : Set Site)) →
      (∀ i, 0 ≤ E i) → (∀ i ∈ s, prediction (X i) (q i) ≤ E i) →
      (∀ i ∉ s, ∀ σ, |X i σ| ≤ E i) → |Transfer.productWord ν X x| ≤ C ^ m * ∏ i, E i := by
  obtain ⟨C, hC, hc⟩ := cost_inner ht
  refine ⟨max C 1, lt_max_of_lt_left hC, ?_⟩
  intro m x q X s E hx hb hs hE hp hn
  let e : Fin s.card ≃ s := s.equivFin.symm
  let x' := fun k => x (e k)
  let q' := fun k => q (e k)
  let Y := fun k => gibbsAverage (box (q (e k) - 1)) (X (e k))
  have hre (f : Fin m → ℝ) : ∏ k, f (e k) = ∏ i ∈ s, f i :=
    (Equiv.prod_comp e fun i : s => f i).trans (Finset.prod_coe_sort s f)
  have hq (k) : 2 ≤ q' k := (hx _ (e k).property).1
  have hq₀ (k) : 0 < q' k := lt_of_lt_of_le (by decide) (hq k)
  have ha : Compact.ApartAt x' q' := fun k l hkl =>
    (hx _ (e k).property).2 _ fun h => hkl (e.injective (Subtype.ext h))
  have hw := ha.walls hν hC hq₀ (fun k => hc _ (hq k)) (F := Y) (fun k => (hb _).gibbsAverage _)
    (fun k => wall_dependsOn (hq₀ k) (hb _).1 (hs _))
  have hw' : (∫ σ, |boxWord x' Y σ| ∂ν.toMeasure) ≤ C ^ s.card * ∏ i ∈ s, E i := by
    refine hw.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC.le _))
    rw [← hre]
    refine Finset.prod_le_prod₀ (fun k _ => integral_nonneg fun _ => abs_nonneg _) fun k _ => ?_
    exact (prediction_wall (hb _).1 _).symm.trans_le (hp _ (e k).property)
  have hpoint (σ : SpinConfiguration 2) : |boxWord x (averaged q X s) σ| ≤
      (∏ i ∈ sᶜ, E i) * |boxWord x' Y σ| := by
    have h₁ : |boxWord x' Y σ| = ∏ i ∈ s, |averaged q X s i
        (QFTInfra.Lattice.MaximalCorrelation.translate (x i) σ)| := by
      rw [boxWord, Finset.abs_prod, ← hre]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [averaged, (e k).property, ite_true]
      rfl
    rw [h₁, boxWord, Finset.abs_prod, ← Finset.prod_mul_prod_compl s, mul_comm]
    refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_)
      (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    intro i hi
    have hi' := Finset.mem_compl.mp hi
    simp only [averaged, hi', ite_false]
    exact hn i hi' _
  have hY : IsBoundedObservable (boxWord x' Y) :=
    IsBoundedObservable.prod (fun k σ => Y k
      (QFTInfra.Lattice.MaximalCorrelation.translate (x' k) σ))
      (fun k => ((hb _).gibbsAverage _).translate _)
  have hcard : C ^ s.card ≤ (max C 1) ^ m :=
    (pow_le_pow_left₀ hC.le (le_max_left _ _) _).trans
      (pow_le_pow_right₀ (le_max_right _ _) ((Finset.card_le_univ s).trans_eq (Fintype.card_fin m)))
  calc
    |Transfer.productWord ν X x| = |∫ σ, boxWord x (averaged q X s) σ ∂ν.toMeasure| :=
      congrArg abs (condition hν hx hb hs (Finset.Subset.refl s)).symm
    _ ≤ ∫ σ, (∏ i ∈ sᶜ, E i) * |boxWord x' Y σ| ∂ν.toMeasure :=
      abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
        (Eventually.of_forall fun _ => abs_nonneg _)
        ((hY.integrable _).abs.const_mul _) (Eventually.of_forall hpoint))
    _ ≤ (∏ i ∈ sᶜ, E i) * (C ^ s.card * ∏ i ∈ s, E i) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hw' (Finset.prod_nonneg fun i _ => hE i)
    _ = C ^ s.card * ∏ i, E i := by
      rw [← Finset.prod_mul_prod_compl s E]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Finset.prod_nonneg fun i _ => hE i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound
end
