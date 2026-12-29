module

public import Mathlib.MeasureTheory.Measure.Prod

/-! Transfer an almost-everywhere statement about two pairs of independent samples. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open MeasureTheory

variable {A B Y Z : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Y] [MeasurableSpace Z]

theorem ae_four {ν : Measure B} {m : Measure A} [SFinite ν] [SFinite m] {ν' : Measure Y} {m' : Measure Z}
    [SFinite ν'] [SFinite m'] {β : B → Y} {α : A → Z} (hβ : Measurable β) (hα : Measurable α)
    (hν : ν' ≪ ν.map β) (hm : m' ≪ m.map α) {S : Set ((Y × Y) × (Z × Z))} (hS : MeasurableSet S)
    (h : ∀ᵐ b ∂ν, ∀ᵐ b' ∂ν, ∀ᵐ a ∂m, ∀ᵐ a' ∂m, ((β b,β b'),(α a,α a')) ∈ S) :
    ∀ᵐ w ∂(ν'.prod ν').prod (m'.prod m'), w ∈ S := by
  let Φ (w : (B × B) × (A × A)) : (Y × Y) × (Z × Z) := ((β w.1.1,β w.1.2),(α w.2.1,α w.2.2))
  have hΦ : Measurable Φ := ((hβ.comp measurable_fst.fst).prodMk (hβ.comp measurable_fst.snd)).prodMk
    ((hα.comp measurable_snd.fst).prodMk (hα.comp measurable_snd.snd))
  have hs : MeasurableSet (Φ ⁻¹' S) := hΦ hS
  have hp : MeasurableSet {bb : B × B | (m.prod m) (Prod.mk bb ⁻¹' (Φ ⁻¹' S)ᶜ) = 0} :=
    measurableSet_eq_fun (measurable_measure_prodMk_left hs.compl) measurable_const
  have h₁ : ∀ᵐ bb ∂ν.prod ν, ∀ᵐ aa ∂m.prod m, (bb,aa) ∈ Φ ⁻¹' S := by
    refine (Measure.ae_prod_iff_ae_ae (p := fun bb => ∀ᵐ aa ∂m.prod m, (bb,aa) ∈ Φ ⁻¹' S) hp).mpr ?_
    filter_upwards [h] with b hb
    filter_upwards [hb] with b' hb'
    exact (Measure.ae_prod_iff_ae_ae (p := fun aa => ((b,b'),aa) ∈ Φ ⁻¹' S)
      (measurable_prodMk_left hs)).mpr hb'
  have h₂ : ∀ᵐ w ∂(ν.prod ν).prod (m.prod m), Φ w ∈ S :=
    (Measure.ae_prod_iff_ae_ae (p := fun w => w ∈ Φ ⁻¹' S) hs).mpr h₁
  have hmap : ((ν.prod ν).prod (m.prod m)).map Φ =
      ((ν.map β).prod (ν.map β)).prod ((m.map α).prod (m.map α)) := by
    rw [Measure.map_prod_map ν ν hβ hβ,Measure.map_prod_map m m hα hα,
      Measure.map_prod_map (ν.prod ν) (m.prod m) (hβ.prodMap hβ) (hα.prodMap hα)]
    rfl
  refine ((hν.prod hν).prod (hm.prod hm)).ae_le ?_
  change ∀ᵐ w ∂((ν.map β).prod (ν.map β)).prod ((m.map α).prod (m.map α)), w ∈ S
  rw [← hmap]
  exact (ae_map_iff hΦ.aemeasurable hS).mpr h₂

/-- Read the product statement one sample at a time. -/
theorem four_iterate {ν : Measure Y} {m : Measure Z} [SFinite ν] [SFinite m]
    {p : (Y × Y) × (Z × Z) → Prop} (h₃ : ∀ᵐ w ∂(ν.prod ν).prod (m.prod m), p w) :
    ∀ᵐ y ∂ν, ∀ᵐ y' ∂ν, ∀ᵐ z ∂m, ∀ᵐ z' ∂m, p ((y,y'),(z,z')) := by
  filter_upwards [Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod h₃)] with y hy
  filter_upwards [hy] with y' hy'
  exact Measure.ae_ae_of_ae_prod hy'

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
