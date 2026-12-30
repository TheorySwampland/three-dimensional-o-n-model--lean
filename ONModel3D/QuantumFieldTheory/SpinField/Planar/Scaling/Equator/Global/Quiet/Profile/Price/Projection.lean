module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Weight
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Packing

/-! The same wall projection works in any enlarged volume. Only the
field on the original region needs to vanish near the holes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price

open NonGaussian MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Gap
open Shield (part part_nonneg)

variable {ι : Type} {Ω D S : Finset Site} {b : ι → Hole} {s : Finset ι}
    {H : Observable} {C : ℝ} {a : Site → ℝ}

def bundle (b : ι → Hole) (s : Finset ι) (H : Observable) : Observable :=
  fun σ => (∏ i ∈ s, (b i).value σ) * H σ

def projected (b : ι → Hole) (s : Finset ι) (H : Observable) : Observable :=
  fun σ => (∏ i ∈ s, (b i).projected σ) * H σ

theorem mean_part (h : D ⊆ Ω) (a : Site → ℝ) (F : Observable) :
    mean D (part Ω a) F = mean D a F := by
  have he : weight D (part Ω a) = weight D a := by
    funext σ
    simp only [weight,Screen.Positive.Exterior.signal,Pi.zero_apply,zero_mul,Finset.sum_const_zero,
      Real.exp_zero,mul_one]
    refine congrArg Real.exp (Finset.sum_congr rfl fun i _ => ?_)
    exact congrArg (· * (σ i.val).val 0) (ite_eq_left (h i.property))
  rw [mean,mean,he]

theorem weight_support_on (ha : ∀ x ∈ D, x ∉ S → a x = 0) :
    DependsOn (weight D a) (S : Set Site) := by
  intro σ τ h
  simp only [weight,Screen.Positive.Exterior.signal,Pi.zero_apply,zero_mul,Finset.sum_const_zero,
    Real.exp_zero,mul_one]
  refine congrArg Real.exp (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hi : i.val ∈ S
  · rw [h _ hi]
  · rw [ha _ i.property hi,zero_mul,zero_mul]

theorem Packing.extend (h : Packing D S b s) (hd : D ⊆ Ω) :
    Packing Ω (S ∪ (Ω \ D)) b s := by
  refine ⟨Finset.union_subset (h.inside.trans hd) Finset.sdiff_subset,
    fun i hi => (h.room i hi).trans hd,?_,h.apart⟩
  intro i hi
  exact Finset.disjoint_union_left.mpr ⟨h.clear i hi,
    Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2 (h.room i hi hy)⟩

theorem extend_zero (ha : ∀ x ∈ D, x ∉ S → a x = 0) :
    ∀ x ∈ Ω, x ∉ S ∪ (Ω \ D) → a x = 0 := by
  intro x hx hn
  obtain ⟨hs,hD⟩ := not_or.mp (mt Finset.mem_union.mpr hn)
  exact ha x (Classical.byContradiction fun h => hD (Finset.mem_sdiff.mpr ⟨hx,h⟩)) hs

theorem Packing.replace (h : Packing D S b s) (ha : ∀ x ∈ D, x ∉ S → a x = 0)
    (hH : IsBoundedObservable H) (hs : DependsOn H (S : Set Site)) :
    mean D a (bundle b s H) = mean D a (projected b s H) := by
  classical
  have h₁ := h.project (hH.mul (weight_bounded D a))
    (fun _ _ he => congrArg₂ (· * ·) (hs he) (weight_support_on ha he))
  simp only [mean_eq,bundle,projected,mul_assoc,h₁]

private theorem projected_estimate (hc : Rate C) (h : Packing D S b s) (ha : 0 ≤ a)
    (hw : ∀ x ∉ S, a x = 0) (hH : IsBoundedObservable H) (hs : DependsOn H (S : Set Site)) :
    mean D a (fun σ => |projected b s H σ|) ≤
      (∏ i ∈ s, C * (b i).charge) * mean (remaining D b s) a (fun σ => |H σ|) := by
  classical
  let E := remaining D b s
  have he : E ⊆ D := Finset.sdiff_subset
  have hw' : ∀ x ∉ E, a x = 0 := fun x hx => hw x (fun hm => hx (h.subset hm))
  have hg := projected_bound hc h (hH.mul (weight_bounded D a))
    (fun _ _ he => congrArg₂ (· * ·) (hs he) (weight_support D hw he))
  simp only [abs_mul,abs_of_pos (weight_pos D a _)] at hg
  rw [mean_eq,mean_eq,← mul_div_assoc,weight_eq he hw']
  simp only [projected,abs_mul,mul_assoc]
  exact (div_le_div_of_nonneg_right hg (mass_pos D a).le).trans
    (div_le_div_of_nonneg_left (mul_nonneg (hc.price_nonneg b s)
      (integral_nonneg fun σ => mul_nonneg (abs_nonneg _) (weight_pos D a σ).le))
        (mass_pos E a) (mass_le he ha hw'))

theorem Rate.projected_le (hc : Rate C) (h : Packing D S b s) (ha : 0 ≤ a)
    (hw : ∀ x ∈ D, x ∉ S → a x = 0) (hH : IsBoundedObservable H) (hs : DependsOn H (S : Set Site)) :
    mean D a (fun σ => |projected b s H σ|) ≤
      (∏ i ∈ s, C * (b i).charge) * mean (remaining D b s) a (fun σ => |H σ|) := by
  have hz : ∀ x ∉ S, part D a x = 0 := by
    intro x hx
    by_cases hy : x ∈ D
    · exact (ite_eq_left hy).trans (hw x hy hx)
    · exact ite_eq_right hy
  have he := projected_estimate hc h (part_nonneg D ha) hz hH hs
  rw [mean_part (Finset.Subset.refl D),mean_part (D := remaining D b s) (Ω := D) Finset.sdiff_subset] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price
end
