module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Sites.Coordinates

/-! The conditional laws in the paired amplitude are the original spin
laws of the two core records and of their joint core. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset

open Matrix MeasureTheory UniqueCFT.Entropy
open Plane (block)
open Plane.Bridge (Config)
open Recovery.Block.Variation (cell)

local notation "Pattern" => UniqueCFT.Entropy.Pattern

private theorem array_left_weight {α : Type} [DecidableEq α] (μ : ProbabilityMeasure (α → Bool))
    {s t S T D : Finset α} (hs : s ⊆ S) (ht : t ⊆ T) (hd : Disjoint S T)
    (x : Pattern s × Pattern (S \ s)) :
    Label.left (Label.Plane.array μ D hs ht hd) x =
      UniqueCFT.Entropy.weight μ ((Mutual.subsetSplit hs).symm x) := by
  rw [Label.left,Finset.sum_comm]
  simp_rw [Label.Plane.array_row]
  let g (y : Pattern T) :=
    UniqueCFT.Entropy.weight μ ((split hd rfl).symm ((Mutual.subsetSplit hs).symm x,y))
  change (∑ y, g ((Mutual.subsetSplit ht).symm y)) = _
  rw [(Mutual.subsetSplit ht).symm.sum_comp g]
  simp only [g,UniqueCFT.Entropy.weight,cylinder_split_symm]
  exact sum_inter_cylinder μ _ (measurableSet_cylinder _)

private theorem array_right_weight {α : Type} [DecidableEq α] (μ : ProbabilityMeasure (α → Bool))
    {s t S T D : Finset α} (hs : s ⊆ S) (ht : t ⊆ T) (hd : Disjoint S T)
    (y : Pattern t × Pattern (T \ t)) :
    Label.right (Label.Plane.array μ D hs ht hd) y =
      UniqueCFT.Entropy.weight μ ((Mutual.subsetSplit ht).symm y) := by
  rw [Label.right,Finset.sum_comm]
  simp_rw [Label.Plane.array_row]
  let g (x : Pattern S) :=
    UniqueCFT.Entropy.weight μ ((split hd rfl).symm (x,(Mutual.subsetSplit ht).symm y))
  change (∑ x, g ((Mutual.subsetSplit hs).symm x)) = _
  rw [(Mutual.subsetSplit hs).symm.sum_comp g]
  simp only [g,UniqueCFT.Entropy.weight,cylinder_split_symm]
  simp_rw [Set.inter_comm _ (cylinder ((Mutual.subsetSplit ht).symm y))]
  exact sum_inter_cylinder μ _ (measurableSet_cylinder _)

variable {A B P Q R : Finset Sweep.Site}

theorem kernel_cylinder (ν : ProbabilityMeasure Config) (k : ℕ)
    (u : Entry.Rim A P k) (x : Pattern (block k A)) :
    Clamp.kernel ν.toMeasure (Entry.head A P k) u x =
      (Plane.data ν).toMeasure.real (cylinder x ∩ cylinder u) /
        UniqueCFT.Entropy.weight (Plane.data ν) u := by
  have h₁ : cell (Entry.head A P k) (x,u) = Plane.word ⁻¹' (cylinder x ∩ cylinder u) := by
    ext σ
    simp only [cell,Set.mem_ofPred_eq,Entry.head,Entry.rim,Entry.observe,Prod.mk.injEq,
      Set.mem_preimage,Set.mem_inter_iff,UniqueCFT.Entropy.cylinder]
  have h₂ : cell (Prod.snd ∘ Entry.head A P k) u = Plane.word ⁻¹' cylinder u := rfl
  rw [Clamp.kernel,h₁,h₂,UniqueCFT.Entropy.weight,Plane.data,ProbabilityMeasure.toMeasure_map]
  simp only [measureReal_def,
    Measure.map_apply Plane.measurable_word ((measurableSet_cylinder x).inter (measurableSet_cylinder u)),
    Measure.map_apply Plane.measurable_word (measurableSet_cylinder u)]

theorem conditional_site_left (ν : ProbabilityMeasure Config) (ha : A ⊆ P) (hb : B ⊆ Q)
    (hd : Disjoint P Q) (R : Finset Sweep.Site) (k : ℕ)
    (u : Entry.Rim A P k) (x : Pattern (block k A)) :
    conditional (Label.left (siteTable ν ha hb hd R k)) u x =
      Clamp.kernel ν.toMeasure (Entry.head A P k) u x := by
  let μ := Plane.data ν
  let p := siteTable ν ha hb hd R k
  have hn (t : Pattern (block k A)) : Label.left p (t,u) = μ.toMeasure.real (cylinder t ∩ cylinder u) := by
    change Label.left (siteTable ν ha hb hd R k) (t,u) = _
    rw [siteTable,array_left_weight,UniqueCFT.Entropy.weight,Mutual.subsetSplit,cylinder_split_symm]
  have hd' : ringMass (Label.left p) u = UniqueCFT.Entropy.weight μ u := by
    unfold ringMass
    simp_rw [hn,Set.inter_comm _ (cylinder u)]
    exact sum_inter_cylinder μ _ (measurableSet_cylinder u)
  rw [conditional,kernel_cylinder]
  change Label.left p (x,u) / ringMass (Label.left p) u = _
  rw [hn,hd']

theorem conditional_site_right (ν : ProbabilityMeasure Config) (ha : A ⊆ P) (hb : B ⊆ Q)
    (hd : Disjoint P Q) (R : Finset Sweep.Site) (k : ℕ)
    (v : Entry.Rim B Q k) (y : Pattern (block k B)) :
    conditional (Label.right (siteTable ν ha hb hd R k)) v y =
      Clamp.kernel ν.toMeasure (Entry.head B Q k) v y := by
  let μ := Plane.data ν
  let p := siteTable ν ha hb hd R k
  have hn (t : Pattern (block k B)) : Label.right p (t,v) = μ.toMeasure.real (cylinder t ∩ cylinder v) := by
    change Label.right (siteTable ν ha hb hd R k) (t,v) = _
    rw [siteTable,array_right_weight,UniqueCFT.Entropy.weight,Mutual.subsetSplit,cylinder_split_symm]
  have hd' : ringMass (Label.right p) v = UniqueCFT.Entropy.weight μ v := by
    unfold ringMass
    simp_rw [hn,Set.inter_comm _ (cylinder v)]
    exact sum_inter_cylinder μ _ (measurableSet_cylinder v)
  rw [conditional,kernel_cylinder]
  change Label.right p (y,v) / ringMass (Label.right p) v = _
  rw [hn,hd']

theorem siteTable_core_law (ν : ProbabilityMeasure Config) (ha : A ⊆ P) (hb : B ⊆ Q)
    (hd : Disjoint P Q) (hR : P ∪ Q ⊆ R) (k : ℕ)
    (x : SiteCore A B k) (r : SiteRecord A B P Q R k) :
    siteTable ν ha hb hd R k ((x.1,r.1.1),(x.2,r.1.2)) r.2 =
      (Plane.data ν).toMeasure.real
        (cylinder ((coreCoordinates ha hb hd k).symm x) ∩
         cylinder ((recordCoordinates ha hb hd hR k).symm r)) := by
  let e := Mutual.subsetSplit (Plane.block_mono (le_refl k) (core_subset ha hb hR))
  let f := coreCoordinates ha hb hd k
  let g := recordCoordinates ha hb hd hR k
  have he : (siteCoordinates ha hb hd hR k).symm (((x.1,r.1.1),(x.2,r.1.2)),r.2) =
      e.symm (f.symm x,g.symm r) := by
    apply (jointCoordinates ha hb hd hR k).injective
    calc
      _ = (x,r) := by
        rw [jointCoordinates,Equiv.trans_apply,Equiv.apply_symm_apply]
        rfl
      _ = _ := by
        rw [jointCoordinates_split]
        change (x,r) = (f.prodCongr g) (e (e.symm (f.symm x,g.symm r)))
        simp only [Equiv.apply_symm_apply,Equiv.prodCongr_apply,Prod.map]
  rw [siteTable_weight ν ha hb hd hR,he,UniqueCFT.Entropy.weight]
  rw [show e = Mutual.subsetSplit _ from rfl,Mutual.subsetSplit,cylinder_split_symm]

theorem ringWeight_site (ν : ProbabilityMeasure Config) (ha : A ⊆ P) (hb : B ⊆ Q)
    (hd : Disjoint P Q) (hR : P ∪ Q ⊆ R) (k : ℕ)
    (u : Entry.Rim A P k) (v : Entry.Rim B Q k) (z : SiteExterior P Q R k) :
    ringWeight (siteTable ν ha hb hd R k) u v z =
      UniqueCFT.Entropy.weight (Plane.data ν) ((recordCoordinates ha hb hd hR k).symm ((u,v),z)) := by
  let μ := Plane.data ν
  let q := (recordCoordinates ha hb hd hR k).symm ((u,v),z)
  let g (w : SiteCore A B k) := μ.toMeasure.real
    (cylinder ((coreCoordinates ha hb hd k).symm w) ∩ cylinder q)
  calc
    _ = ∑ x, ∑ y, g (x,y) := by
      unfold ringWeight
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        siteTable_core_law ν ha hb hd hR k (x,y) ((u,v),z)
    _ = ∑ w, g w := (Fintype.sum_prod_type g).symm
    _ = UniqueCFT.Entropy.weight μ q := by
      simp only [g,Set.inter_comm _ (cylinder q)]
      rw [(coreCoordinates ha hb hd k).symm.sum_comp
        (fun x => μ.toMeasure.real (cylinder q ∩ cylinder x))]
      exact sum_inter_cylinder μ _ (measurableSet_cylinder q)

theorem kernel_site_joint (ν : ProbabilityMeasure Config) (ha : A ⊆ P) (hb : B ⊆ Q)
    (hd : Disjoint P Q) (hR : P ∪ Q ⊆ R) (k : ℕ)
    (x : SiteCore A B k) (r : SiteRecord A B P Q R k) :
    Clamp.kernel ν.toMeasure (Entry.head (A ∪ B) R k) ((recordCoordinates ha hb hd hR k).symm r)
      ((coreCoordinates ha hb hd k).symm x) =
      siteTable ν ha hb hd R k ((x.1,r.1.1),(x.2,r.1.2)) r.2 /
        ringWeight (siteTable ν ha hb hd R k) r.1.1 r.1.2 r.2 := by
  rw [kernel_cylinder,ringWeight_site ν ha hb hd hR,siteTable_core_law ν ha hb hd hR]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset
end
