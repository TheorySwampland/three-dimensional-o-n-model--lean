module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Cover.Projection

/-! Undo both wall projections. The inner projection can be undone
first because the outer projection is exterior. The restored inner
weight is still entirely inside the far wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Cover

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction.WallGate
open Thermal.Ring (radius)

variable {B K n : ℕ} {p : Wall.Pair} {f : SpinConfiguration 2 → ℝ}

theorem back_bounded (p : Wall.Pair) : IsBoundedObservable p.back :=
  ⟨p.back_measurable,‖p.Y‖,fun σ => by simpa only [Real.norm_eq_abs] using p.back_bound σ⟩

theorem outer_bounded (hg : Wall.Geometry p B K n) : IsBoundedObservable (outerDensity p B n) :=
  back_bounded (auxiliary hg)

theorem inner_total (p : Wall.Pair) (B K n : ℕ) :
    (∫ σ, innerDensity p B K n σ ∂Wall.vacuum) = 1 := by
  have he := inner_read (p := p) (B := B) (K := K) (n := n) (f := fun _ => 1)
    measurable_const (fun _ _ _ => rfl) (integrable_const _)
  simpa only [mul_one] using he.trans (by
    simp only [mul_one]
    exact Door.integral_factor ..)

theorem outer_total (hg : Wall.Geometry p B K n) :
    (∫ σ, outerDensity p B n σ ∂Wall.vacuum) = 1 := by
  have he := outer_read hg (f := fun _ => 1) measurable_const (fun _ _ _ => rfl)
  simpa only [one_mul] using he.trans (by
    simp only [one_mul]
    exact Door.integral_factor ..)

theorem restore (hg : Wall.Geometry p B K n) (hf : IsBoundedObservable f)
    (hs : DependsOn f p.region) :
    (∫ σ, innerDensity p B K n σ * outerDensity p B n σ * f σ ∂Wall.vacuum) =
      ∫ σ, density (first B K n) σ * density (second B n) σ * f σ ∂Wall.vacuum := by
  have hm := (outer_bounded hg).mul hf
  have hd : DependsOn (fun σ => outerDensity p B n σ * f σ) (p.A : Set Site)ᶜ := by
    intro σ τ he
    refine congrArg₂ (· * ·) (outer_support hg ?_) (hs fun _ hx => he _ hx.2)
    exact fun x hx => he _ (fun hu => (Finset.mem_sdiff.mp hx).2
      (p.nested (subset_neighborhood _ hu)))
  have hI : DependsOn (density (first B K n)) (p.D : Set Site) :=
    (Door.factor_depends _ (first_ends hg)).mono (Finset.coe_subset.mpr p.nested)
  have hD : DependsOn (fun σ => density (first B K n) σ * f σ) (p.D : Set Site) :=
    fun _ _ he => congrArg₂ (· * ·) (hI he) (hs fun _ hx => he _ hx.1)
  have hi := inner_read (B := B) (K := K) (n := n) hm.1 hd (hm.integrable _)
  have ho := outer_read hg (f := fun σ => density (first B K n) σ * f σ)
    ((density (first B K n)).continuous.measurable.mul hf.1) hD
  simp only [← mul_assoc] at hi
  simp only [mul_right_comm (density _ _) (f _)] at ho
  exact hi.trans ho

/-- The product of the two independently normalized wall densities
gives the doubly cut law, times precisely one partition quotient. -/
theorem identity (hg : Wall.Geometry p B K n) (hf : IsBoundedObservable f)
    (hs : DependsOn f (annulus B K n : Set Site)) :
    (∫ σ, innerDensity p B K n σ * outerDensity p B n σ * f σ ∂Wall.vacuum) =
      quotient B K n *
        ∫ σ, f σ ∂(region (cutBox B K n) K (radius B K n) betaChi_pos.le).toMeasure :=
  (restore hg hf (hs.mono (annulus_region hg))).trans (joint hg hf hs)

theorem product_total (hg : Wall.Geometry p B K n) :
    (∫ σ, innerDensity p B K n σ * outerDensity p B n σ ∂Wall.vacuum) = quotient B K n := by
  simpa using identity hg (f := fun _ => 1) (.of_continuous continuous_const) (fun _ _ _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Cover
