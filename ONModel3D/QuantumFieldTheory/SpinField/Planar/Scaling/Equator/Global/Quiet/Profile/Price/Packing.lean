module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Hole

/-! The supports of a family of signed readings may have different radii.
Keep the products signed until each interior has been resampled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price

open NonGaussian MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Gap

variable {ι : Type} {D S : Finset Site} {b : ι → Hole} {s : Finset ι} {H : Observable}

/-- The eightfold boxes are disjoint and the spectator avoids all of them. -/
structure Packing (D S : Finset Site) (b : ι → Hole) (s : Finset ι) : Prop where
  inside : S ⊆ D
  room : ∀ i ∈ s, (b i).guard ⊆ D
  clear : ∀ i ∈ s, Disjoint S (b i).guard
  apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (b i).guard (b j).guard

/-- Volume left when every fourfold box is cut out. -/
def remaining (D : Finset Site) (b : ι → Hole) (s : Finset ι) : Finset Site :=
  D \ s.biUnion (fun i => (b i).core)

theorem Packing.subset (h : Packing D S b s) : S ⊆ remaining D b s := by
  intro x hx
  refine Finset.mem_sdiff.mpr ⟨h.inside hx,?_⟩
  intro hm
  obtain ⟨i,hi,hx'⟩ := Finset.mem_biUnion.mp hm
  exact Finset.disjoint_left.mp (h.clear i hi) hx ((b i).core_subset hx')

theorem product_bounded (s : Finset ι) (X : ι → Observable)
    (hx : ∀ i, IsBoundedObservable (X i)) :
    IsBoundedObservable (fun σ => ∏ i ∈ s, X i σ) := by
  simp only [← Finset.prod_coe_sort s]
  exact IsBoundedObservable.prod (fun i : ↥s => X i.val) (fun i => hx i.val)

namespace Packing

variable [DecidableEq ι] {i : ι}

theorem rest (h : Packing D S b (insert i s)) (hi : i ∉ s) {j : ι} (hj : j ∈ s) :
    (b j).guard ⊆ D \ (b i).guard := by
  have hh : j ∈ insert i s := Finset.mem_insert_of_mem hj
  have he := h.apart j hh i (Finset.mem_insert_self ..) (fun e => hi (e ▸ hj))
  exact fun _ hu => Finset.mem_sdiff.mpr ⟨h.room j hh hu, Finset.disjoint_left.mp he hu⟩

theorem outside (h : Packing D S b (insert i s)) : S ⊆ D \ (b i).guard :=
  fun _ hu => Finset.mem_sdiff.mpr ⟨h.inside hu,
    Finset.disjoint_left.mp (h.clear i (Finset.mem_insert_self ..)) hu⟩

theorem after_cut (h : Packing D S b (insert i s)) (hi : i ∉ s) :
    Packing (D \ (b i).core) S b s := by
  have he : D \ (b i).guard ⊆ D \ (b i).core :=
    Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (b i).core_subset
  exact ⟨h.outside.trans he, fun _ hj => (h.rest hi hj).trans he,
    fun j hj => h.clear j (Finset.mem_insert_of_mem hj),
    fun j hj k hk => h.apart j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)⟩

theorem after_update (h : Packing D S b (insert i s)) (hi : i ∉ s) :
    Packing D ((b i).guard ∪ S) b s := by
  refine ⟨Finset.union_subset (h.room i (Finset.mem_insert_self ..)) h.inside,
    fun j hj => h.room j (Finset.mem_insert_of_mem hj),?_,
    fun j hj k hk => h.apart j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)⟩
  intro j hj
  exact Finset.disjoint_union_left.mpr
    ⟨h.apart i (Finset.mem_insert_self ..) j (Finset.mem_insert_of_mem hj) (fun e => hi (e.symm ▸ hj)),
      h.clear j (Finset.mem_insert_of_mem hj)⟩

theorem spectator (h : Packing D S b (insert i s)) (hi : i ∉ s)
    (hs : DependsOn H (S : Set Site)) (X : ι → Observable)
    (hx : ∀ j, DependsOn (X j) ((b j).guard : Set Site)) :
    DependsOn (fun σ => (∏ j ∈ s, X j σ) * H σ) (↑(D \ (b i).guard) : Set Site) := by
  intro σ τ he
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j hj => ?_)
    ((hs.mono (Finset.coe_subset.mpr h.outside)) he)
  exact ((hx j).mono (Finset.coe_subset.mpr (h.rest hi hj))) he

theorem project (h : Packing D S b s) (hH : IsBoundedObservable H)
    (hs : DependsOn H (S : Set Site)) :
    (∫ σ, (∏ i ∈ s, (b i).value σ) * H σ ∂(Report.freeLaw D).toMeasure) =
      ∫ σ, (∏ i ∈ s, (b i).projected σ) * H σ ∂(Report.freeLaw D).toMeasure := by
  induction s using Finset.induction_on generalizing S H with
  | empty => simp
  | @insert i s hi ih =>
    have h₁ := (b i).replace (h.room i (Finset.mem_insert_self ..))
      ((product_bounded s _ (fun j => (b j).value_bounded)).mul hH)
      (h.spectator hi hs _ (fun j => (b j).value_support))
    have h₂ := ih (h.after_update hi) ((b i).projected_bounded.mul hH)
      (fun _ _ he => congrArg₂ (· * ·)
        (((b i).projected_support.mono (Finset.coe_subset.mpr Finset.subset_union_left)) he)
        ((hs.mono (Finset.coe_subset.mpr Finset.subset_union_right)) he))
    simp only [Finset.prod_insert hi,mul_assoc]
    rw [h₁]
    simpa only [mul_left_comm ((b i).projected _) _ (H _)] using h₂

end Packing

theorem remaining_insert [DecidableEq ι] (D : Finset Site) (b : ι → Hole) (i : ι) (s : Finset ι) :
    remaining D b (insert i s) = remaining (D \ (b i).core) b s := by
  ext x
  simp only [remaining,Finset.biUnion_insert,Finset.mem_sdiff,Finset.mem_union,not_or,and_assoc]

private theorem projected_bound [DecidableEq ι] {C : ℝ} (hc : Rate C)
    (h : Packing D S b s) (hH : IsBoundedObservable H) (hs : DependsOn H (S : Set Site)) :
    (∫ σ, |(∏ i ∈ s, (b i).projected σ) * H σ| ∂(Report.freeLaw D).toMeasure) ≤
      (∏ i ∈ s, C * (b i).charge) *
        ∫ σ, |H σ| ∂(Report.freeLaw (remaining D b s)).toMeasure := by
  induction s using Finset.induction_on generalizing D with
  | empty => simp [remaining]
  | @insert i s hi ih =>
    have h₁ := hc.bound (b i) (h.room i (Finset.mem_insert_self ..))
      ((product_bounded s _ (fun j => (b j).projected_bounded)).mul hH)
      (h.spectator hi hs _ (fun j => (b j).projected_support))
    have h₂ := mul_le_mul_of_nonneg_left (ih (h.after_cut hi))
      (mul_nonneg hc.pos.le (b i).charge_nonneg)
    simp only [remaining_insert,Finset.prod_insert hi,mul_assoc,abs_mul]
    simpa only [abs_mul,mul_assoc] using h₁.trans h₂

/-- All signed local readings are paid for by the product of their wall
prices. The spectator norm is taken on the graph with every core removed. -/
theorem Rate.product {C : ℝ} (hc : Rate C) (h : Packing D S b s)
    (hH : IsBoundedObservable H) (hs : DependsOn H (S : Set Site)) :
    |∫ σ, (∏ i ∈ s, (b i).value σ) * H σ ∂(Report.freeLaw D).toMeasure| ≤
      (∏ i ∈ s, C * (b i).charge) *
        ∫ σ, |H σ| ∂(Report.freeLaw (remaining D b s)).toMeasure := by
  classical
  rw [h.project hH hs]
  exact abs_integral_le_integral_abs.trans (projected_bound hc h hH hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price
end
