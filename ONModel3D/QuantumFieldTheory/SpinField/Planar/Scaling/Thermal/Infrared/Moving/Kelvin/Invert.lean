module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Trial.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Exterior
import Mathlib.Tactic.Ring

/-! A probe in the punctured unit ball corresponds to ordinary lattice
sites tested with the Kelvin action of half the field dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin

open Critical MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress.Geometry
open Stress.Shear.Net.Quadrature (tile)
open Stress.Insertion.Radial.Buffer (mass)
open Stress.Multiple.Expansion.Window (Block kelvin kelvin_acts Valid)
open Uniqueness.Rank.Radial.Angular
open Uniqueness.Rank.Radial.Angular.Lattice (Angle)
open Planar.Recovery.Layer.Match.Sphere (unit)
open FirstZero.Ball (Away)
open UniqueCFT.Kelvin (Good positions)

variable {n : ℕ} {g : Fin n → RealTest}

theorem good (hg : Valid g) (i : Fin n) : Good (g i) :=
  ⟨hg.compact i,fun h => (hg.inside i 0 h).1 rfl⟩

theorem exterior (Δ : ℝ) (l : Fin n → Fin 2) (hg : Valid g) :
    Stress.Shear.Net.Window.Exterior ⟨n,l,kelvin (Δ/2) ∘ g⟩ := by
  refine ⟨fun i => ((kelvin_acts _).good (good hg i)).1,?_,?_⟩
  · intro i y hy
    obtain ⟨x,hx,rfl⟩ := (kelvin_acts (Δ/2)).support (good hg i) hy
    obtain ⟨hn,hr⟩ := hg.inside i x hx
    change 1 < radius (inversion x)
    rw [Stress.Insertion.Radial.inv_radius hn]
    exact one_lt_inv₀ (radius_pos hn) |>.mpr hr
  intro i j hij
  exact (Set.disjoint_image_of_injective UniqueCFT.Kelvin.inv_bijective.1
    (hg.disjoint hij)).mono ((kelvin_acts _).support (good hg i))
      ((kelvin_acts _).support (good hg j))

theorem massWindow_apply (Δ : ℝ) {f : RealTest} (hf : Good f) (x : Point 2) :
    massWindow Δ f x = mass Δ x * f x := by
  rw [massWindow,kelvin_acts Δ _ ((kelvin_acts _).good hf),kelvin_acts _ _ hf,
    UniqueCFT.Kelvin.inv_inv]
  by_cases hx : x = 0
  · subst x
    rw [image_eq_zero_of_notMem_tsupport hf.2,mul_zero,mul_zero,mul_zero]
  rw [← mul_assoc]
  change radius x ^ (2*Δ-6) * radius (inversion x) ^ (2*(Δ/2)-6) * f x = _
  rw [Stress.Insertion.Radial.inv_radius hx,← Real.rpow_neg_eq_inv_rpow,
    ← Real.rpow_add (radius_pos hx),show 2*Δ-6 + -(2*(Δ/2)-6) = Δ by ring]
  rfl

theorem massWindow_support (Δ : ℝ) {f : RealTest} (hf : Good f) :
    tsupport ⇑(massWindow Δ f) ⊆ tsupport ⇑f := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (kelvin_acts Δ).support ((kelvin_acts (Δ/2)).good hf) hy
  obtain ⟨z,hz,rfl⟩ := (kelvin_acts (Δ/2)).support hf hx
  rwa [UniqueCFT.Kelvin.inv_inv]

theorem mark (Δ : ℝ) (a b : Spacing) (q : Fin n → Bool) {z : Config 2 n} (hz : Away z) :
    Response.mark Δ unit a b q z = FirstZero.Ball.weight (-(Δ/2)) z • plain a b q (positions z) := by
  have hs : (Response.probe Δ unit a b).site ∘ z = tile a ∘ positions z := by
    funext i
    rw [Function.comp_apply,Response.site,show unit.val = 1 from rfl,one_smul]
    rfl
  have hw : (∏ i, mass Δ (inversion (z i))) = FirstZero.Ball.weight (-(Δ/2)) z := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mass,Stress.Insertion.Radial.inv_radius (hz i),← Real.rpow_neg_eq_inv_rpow,
      show 2 * -(Δ/2) = -Δ by ring]
    rfl
  rw [Response.mark,Lattice.Probe.mode,hs,Lattice.Probe.multiplier,plain,smul_smul]
  simp only [Response.unit,Finset.prod_mul_distrib,Fin.prod_const,hw,mul_comm (b.val^n)]

theorem invert (E : Angle →L[ℝ] ℝ) (Δ : ℝ) (a b : Spacing) (q : Fin n → Bool)
    (hg : Valid g) :
    (∫ z, E (Response.mark Δ unit a b q z) * Response.tensor g z) =
      ∫ y, E (plain a b q y) * Response.tensor (kelvin (Δ/2) ∘ g) y := by
  refine Eq.trans ?_ ((kelvin_acts (Δ/2)).integrate_pull
    (fun y => E (plain a b q y)) g (good hg)).symm
  apply FirstZero.Ball.integrate_congr (good hg)
  intro z hz
  rw [mark Δ a b q hz,map_smul,smul_eq_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin
end
