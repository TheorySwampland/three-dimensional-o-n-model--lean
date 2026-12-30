module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Projection

/-! A projected representative has a controlled first moment in the
reference volume and gives exactly the same joint readings against
remote tests in the full volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price

open NonGaussian MeasureTheory StatisticalMechanics
open Stress.Fixed

variable {ι : Type} {Ω D I S : Finset Site} {b : ι → Hole} {s : Finset ι}
    {F H : Observable} {C M : ℝ} {a : Site → ℝ}

structure Charged (Ω D I : Finset Site) (a : Site → ℝ) (F : Observable) (M : ℝ) : Prop where
  bounded : IsBoundedObservable F
  support : DependsOn F (I : Set Site)
  representative : ∃ P : Observable, IsBoundedObservable P ∧ DependsOn P (I : Set Site) ∧
    mean D a (fun σ => |P σ|) ≤ M ∧
    ∀ Y : Observable, IsBoundedObservable Y → DependsOn Y (↑(Ω \ I) : Set Site) →
      mean Ω a (F * Y) = mean Ω a (P * Y)

theorem Charged.direct (hF : IsBoundedObservable F) (hf : DependsOn F (I : Set Site))
    (hm : mean D a (fun σ => |F σ|) ≤ M) : Charged Ω D I a F M :=
  ⟨hF,hf,F,hF,hf,hm,fun _ _ _ => rfl⟩

theorem Charged.nonneg (h : Charged Ω D I a F M) : 0 ≤ M := by
  obtain ⟨P,_,_,hm,_⟩ := h.representative
  rw [mean_eq] at hm
  refine le_trans ?_ hm
  exact div_nonneg (integral_nonneg fun σ =>
    mul_nonneg (abs_nonneg (P σ)) (weight_pos D a σ).le) (mass_pos D a).le

theorem Packing.charge (h : Packing I S b s) (hc : Rate C) (hI : I ⊆ D) (hD : D ⊆ Ω)
    (ha : 0 ≤ a) (hw : ∀ x ∈ I, x ∉ S → a x = 0)
    (hH : IsBoundedObservable H) (hs : DependsOn H (S : Set Site)) :
    Charged Ω D I a (bundle b s H)
      ((∏ i ∈ s, C * (b i).charge) * mean (remaining D b s) a (fun σ => |H σ|)) := by
  have hs' := hs.mono (Finset.coe_subset.mpr h.inside)
  have h₁ : IsBoundedObservable (bundle b s H) :=
    (product_bounded s _ (fun j => (b j).value_bounded)).mul hH
  have h₂ : IsBoundedObservable (projected b s H) :=
    (product_bounded s _ (fun j => (b j).projected_bounded)).mul hH
  refine ⟨h₁,?_,projected b s H,h₂,?_,?_,?_⟩
  · intro σ τ he
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi => ?_) (hs' he)
    exact ((b i).value_support.mono (Finset.coe_subset.mpr (h.room i hi))) he
  · intro σ τ he
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi => ?_) (hs' he)
    exact ((b i).projected_support.mono (Finset.coe_subset.mpr (h.room i hi))) he
  · exact hc.projected_le (h.extend hI) ha (extend_zero hw) hH
      (hs.mono (Finset.coe_subset.mpr Finset.subset_union_left))
  intro Y hY hy
  have he := (h.extend (hI.trans hD)).replace (extend_zero hw) (hH.mul hY)
    (fun _ _ he => congrArg₂ (· * ·)
      ((hs.mono (Finset.coe_subset.mpr Finset.subset_union_left)) he)
      ((hy.mono (Finset.coe_subset.mpr Finset.subset_union_right)) he))
  simp only [Pi.mul_def,bundle,projected,mul_assoc]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price
end
