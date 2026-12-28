module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Cover.Bound
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Characterize the two pointwise comparisons by separate tests of
the original sources on the actual walls. These tests use the full
normalized deletion weights before either projection. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Cover

open Filter MeasureTheory StatisticalMechanics CenterPlane
open Wall (vacuum rim nearScale farScale)

variable {B K n : ℕ} {p : Wall.Pair} {d C : ℝ}

theorem predict_eq {A : Finset Site} {X : Wall.Observable}
    (hs : DependsOn (Wall.predict A X) (rim A : Set Site)) :
    ⇑(Wall.predict A X) =ᵐ[vacuum] vacuum[⇑X | CenterPlane.observed 2 (rim A : Set Site)] := by
  refine (condExp_eq_of_tests (Wall.integrable X) (Wall.integrable (Wall.predict A X))
    (measurable_observed (Wall.predict A X).continuous.measurable hs) ?_).symm
  intro H hd
  exact Wall.pull X H.continuous.measurable
    (hd.mono fun _ hx => (Finset.mem_sdiff.mp hx).2) (Wall.integrable H)

theorem inner_eq (hg : Wall.Geometry p B K n) :
    ⇑(innerDensity p B K n) =ᵐ[vacuum]
      vacuum[⇑(density (first B K n)) | CenterPlane.observed 2 (rim p.A : Set Site)] :=
  predict_eq (inner_support hg)

theorem outer_eq (hg : Wall.Geometry p B K n) :
    outerDensity p B n =ᵐ[vacuum]
      vacuum[⇑(density (second B n)) | CenterPlane.observed 2 (rim p.D : Set Site)] :=
  (auxiliary hg).back_eq

private theorem event_iff {S : Finset Site} {a : ℝ}
    {X Y : Wall.Observable} {F G : SpinConfiguration 2 → ℝ}
    (hX : F =ᵐ[vacuum] vacuum[⇑X | CenterPlane.observed 2 (S : Set Site)])
    (hY : G =ᵐ[vacuum] vacuum[⇑Y | CenterPlane.observed 2 (S : Set Site)]) :
    (∀ᵐ σ ∂vacuum, a * F σ ≤ C * G σ) ↔
    ∀ E, MeasurableSet[CenterPlane.observed 2 (S : Set Site)] E →
      a * (∫ σ in E, X σ ∂vacuum) ≤ C * ∫ σ in E, Y σ ∂vacuum := by
  let m := CenterPlane.observed 2 (S : Set Site)
  have hm := observed_le 2 (S : Set Site)
  have h₁ : Integrable (fun σ => a * vacuum[⇑X | m] σ) vacuum :=
    integrable_condExp.const_mul _
  have h₂ : Integrable (fun σ => C * vacuum[⇑Y | m] σ) vacuum :=
    integrable_condExp.const_mul _
  have h₃ : StronglyMeasurable[m] (fun σ => a * vacuum[⇑X | m] σ) :=
    stronglyMeasurable_const.mul stronglyMeasurable_condExp
  have h₄ : StronglyMeasurable[m] (fun σ => C * vacuum[⇑Y | m] σ) :=
    stronglyMeasurable_const.mul stronglyMeasurable_condExp
  constructor
  · intro h E he
    rw [← setIntegral_condExp hm (Wall.integrable X) he,← setIntegral_condExp hm (Wall.integrable Y) he,
      ← integral_const_mul,← integral_const_mul]
    refine integral_mono_ae h₁.integrableOn h₂.integrableOn (ae_restrict_of_ae ?_)
    filter_upwards [h,hX,hY] with σ hs hx hy
    rwa [hx,hy] at hs
  · intro h
    have he : ∀ᵐ σ ∂vacuum, a * vacuum[⇑X | m] σ ≤ C * vacuum[⇑Y | m] σ := by
      apply ae_of_ae_trim hm
      refine ae_le_of_forall_setIntegral_le (h₁.trim hm h₃) (h₂.trim hm h₄) ?_
      intro E hE _
      rw [← setIntegral_trim hm h₃ hE,← setIntegral_trim hm h₄ hE,integral_const_mul,
        integral_const_mul,setIntegral_condExp hm (Wall.integrable X) hE,
        setIntegral_condExp hm (Wall.integrable Y) hE]
      exact h E hE
    filter_upwards [he,hX,hY] with σ hs hx hy
    rwa [hx,hy]

theorem iff_rim (hg : Wall.Geometry p B K n) :
    Cover p B K n d C ↔
      (∀ E, MeasurableSet[CenterPlane.observed 2 (rim p.A : Set Site)] E →
        nearScale B K d * (∫ σ in E, p.X σ ∂vacuum) ≤
          C * ∫ σ in E, density (first B K n) σ ∂vacuum) ∧
      (∀ E, MeasurableSet[CenterPlane.observed 2 (rim p.D : Set Site)] E →
        farScale B d * (∫ σ in E, p.Y σ ∂vacuum) ≤
          C * ∫ σ in E, density (second B n) σ ∂vacuum) := by
  rw [← event_iff (predict_eq (Wall.predict_depends p.near)) (inner_eq hg),
    ← event_iff p.back_eq (outer_eq hg)]
  exact ⟨fun h => ⟨h.near,h.far⟩,fun h => ⟨h.1,h.2⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Cover
