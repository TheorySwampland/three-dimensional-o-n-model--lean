module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box.Prediction.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Tower
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Update

/-! Separate updates of a product before conditioning to an enclosing region. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box

open StatisticalMechanics Stress.Fixed Stress.Fixed.Construction

local notation "Ω" => SpinConfiguration 2

private theorem update_factor {ι : Type*} [DecidableEq ι] {I : Finset ι} {i : ι}
    (hi : i ∈ I) {D : Finset Site} {A : ι → Finset Site} {f : ι → Ω → ℝ}
    (hb : ∀ j ∈ I, IsBoundedObservable (f j))
    (hs : ∀ j ∈ I, DependsOn (f j) (A j : Set Site))
    (hd : ∀ j ∈ I.erase i, Disjoint (A j) D) :
    gibbsAverage D (fun σ => ∏ j ∈ I, f j σ) =
      fun σ => ∏ j ∈ I, Function.update f i (gibbsAverage D (f i)) j σ := by
  let H (σ : Ω) := ∏ j ∈ I.erase i, f j σ
  have hH := bounded_product (I.erase i) (fun j hj => hb j (Finset.mem_of_mem_erase hj))
  have hlocal : DependsOn H (D : Set Site)ᶜ := by
    intro σ τ h
    refine Finset.prod_congr rfl fun j hj => hs j (Finset.mem_of_mem_erase hj) fun x hx => ?_
    exact h x (fun hD => Finset.disjoint_left.mp (hd j hj) hx hD)
  have hfactor (σ : Ω) : (∏ j ∈ I, f j σ) = H σ * f i σ :=
    (Finset.prod_erase_mul _ _ hi).symm
  funext σ
  simp_rw [hfactor]
  rw [← Finset.prod_erase_mul _ _ hi, Function.update_self]
  have hrest : (∏ j ∈ I.erase i, Function.update f i (gibbsAverage D (f i)) j σ) = H σ :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest]
  exact Thermal.Infrared.Panel.White.Energy.update_mul NonGaussian.betaChi hH.1 hlocal (hb i hi).1 σ

/-- Updating each factor on its own strict interior preserves the parent
prediction pointwise, provided the updated factor stays local to its own region. -/
theorem parent_average {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (A D : ι → Finset Site) {P : Finset Site} {f : ι → Ω → ℝ}
    (hd : (I : Set ι).PairwiseDisjoint A)
    (hD : ∀ i ∈ I, D i ⊆ A i) (hN : ∀ i ∈ I, neighborhood (D i) ⊆ A i)
    (hP : ∀ i ∈ I, D i ⊆ P)
    (hb : ∀ i ∈ I, IsBoundedObservable (f i))
    (hs : ∀ i ∈ I, DependsOn (f i) (A i : Set Site)) :
    gibbsAverage P (fun σ => ∏ i ∈ I, f i σ) =
      gibbsAverage P (fun σ => ∏ i ∈ I, gibbsAverage (D i) (f i) σ) := by
  let F (s : Finset ι) (i : ι) := if i ∈ s then gibbsAverage (D i) (f i) else f i
  have hB (s : Finset ι) (i : ι) (hi : i ∈ I) : IsBoundedObservable (F s i) := by
    unfold F
    split
    · exact (hb i hi).gibbsAverage _
    · exact hb i hi
  have hS (s : Finset ι) (i : ι) (hi : i ∈ I) :
      DependsOn (F s i) (A i : Set Site) := by
    unfold F
    split
    · refine (gibbsAverage_dependsOn (hb i hi).1 (hs i hi) (D i)).mono ?_
      exact Finset.coe_subset.mpr (Finset.sdiff_subset.trans
        (Finset.union_subset (Finset.Subset.refl _) (hN i hi)))
    · exact hs i hi
  have all (s : Finset ι) (hsub : s ⊆ I) :
      gibbsAverage P (fun σ => ∏ j ∈ I, F s j σ) =
        gibbsAverage P (fun σ => ∏ j ∈ I, f j σ) := by
    induction s using Finset.induction_on with
    | empty => simp [F]
    | @insert i s hi ih =>
      have hiI := hsub (Finset.mem_insert_self i s)
      have hsI : s ⊆ I := (Finset.subset_insert i s).trans hsub
      have he : F (insert i s) =
          Function.update (F s) i (gibbsAverage (D i) (F s i)) := by
        funext j
        by_cases hij : j = i
        · subst j
          simp [F, hi]
        · simp [F, hij]
      have hx (j : ι) (hj : j ∈ I.erase i) : Disjoint (A j) (D i) :=
        (hd (Finset.mem_of_mem_erase hj) hiI (Finset.ne_of_mem_erase hj)).mono_right (hD i hiI)
      rw [he, ← update_factor hiI (hB s) (hS s) hx,
        gibbsAverage_tower (hP i hiI) (bounded_product I (hB s)), ih hsI]
  have he : (fun σ => ∏ j ∈ I, F I j σ) =
      fun σ => ∏ j ∈ I, gibbsAverage (D j) (f j) σ := by
    funext σ
    exact Finset.prod_congr rfl fun j hj => by simp only [F, ite_eq_left hj]
  rw [← he]
  exact (all I (Finset.Subset.refl I)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box
