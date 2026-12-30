module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Packing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Field

/-! Joint wall estimates after adding any nonnegative exterior field.
The spectator is charged at its absolute first moment in the tilted
volume remaining after the local cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price

open NonGaussian MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Gap

variable {ι : Type} {D S : Finset Site} {b : ι → Hole} {s : Finset ι}
    {H : Observable} {C M : ℝ} {a : Site → ℝ}

theorem Rate.price_nonneg (hc : Rate C) (b : ι → Hole) (s : Finset ι) :
    0 ≤ ∏ i ∈ s, C * (b i).charge :=
  Finset.prod_nonneg fun i _ => mul_nonneg hc.pos.le (b i).charge_nonneg

theorem Rate.field (hc : Rate C) (h : Packing D S b s) (ha : 0 ≤ a)
    (hw : ∀ x ∉ S, a x = 0) (hH : IsBoundedObservable H) (hs : DependsOn H (S : Set Site)) :
    |mean D a (fun σ => (∏ i ∈ s, (b i).value σ) * H σ)| ≤
      (∏ i ∈ s, C * (b i).charge) * mean (remaining D b s) a (fun σ => |H σ|) := by
  let E := remaining D b s
  have he : E ⊆ D := Finset.sdiff_subset
  have hw' : ∀ x ∉ E, a x = 0 := fun x hx => hw x (fun hm => hx (h.subset hm))
  have hw₀ := weight_support D hw
  have hg := hc.product h (hH.mul (weight_bounded D a))
    (fun _ _ he => congrArg₂ (· * ·) (hs he) (hw₀ he))
  simp only [abs_mul,abs_of_pos (weight_pos D a _)] at hg
  rw [mean_eq,mean_eq,abs_div,abs_of_pos (mass_pos _ _),← mul_div_assoc,weight_eq he hw']
  simp only [mul_assoc]
  exact (div_le_div_of_nonneg_right hg (mass_pos D a).le).trans
    (div_le_div_of_nonneg_left (mul_nonneg (hc.price_nonneg b s)
      (integral_nonneg fun σ => mul_nonneg (abs_nonneg _) (weight_pos D a σ).le))
        (mass_pos E a) (mass_le he ha hw'))

theorem Rate.bounded (hc : Rate C) (h : Packing D S b s) (ha : 0 ≤ a)
    (hw : ∀ x ∉ S, a x = 0) (hH : IsBoundedObservable H) (hs : DependsOn H (S : Set Site))
    (hu : ∀ σ, |H σ| ≤ M) :
    |mean D a (fun σ => (∏ i ∈ s, (b i).value σ) * H σ)| ≤
      (∏ i ∈ s, C * (b i).charge) * M :=
  (hc.field h ha hw hH hs).trans
    (mul_le_mul_of_nonneg_left (mean_abs_le _ _ hH hu) (hc.price_nonneg b s))

theorem Rate.single_mean (hc : Rate C) (q : Hole) (hd : q.guard ⊆ D) (ha : 0 ≤ a)
    (hw : ∀ x ∉ D \ q.guard, a x = 0) :
    |mean D a q.value| ≤ C * q.charge := by
  have h : Packing D (D \ q.guard) (fun _ : Unit => q) {()} :=
    ⟨Finset.sdiff_subset,fun _ _ => hd,
      fun _ _ => Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2,
      fun _ _ _ _ he => (he (Subsingleton.elim ..)).elim⟩
  have hb : IsBoundedObservable (fun _ => (1:ℝ)) := .of_continuous continuous_const
  simpa using hc.bounded h ha hw hb (fun _ _ _ => rfl)
    (fun _ => abs_one.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price
end
