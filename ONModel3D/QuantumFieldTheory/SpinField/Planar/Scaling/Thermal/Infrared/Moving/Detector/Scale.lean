module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Detector.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Scale

/-! A dilation of the exterior magnetic windows becomes reciprocal
flow on the single centered radial vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Detector

open Filter
open scoped Topology InnerProductSpace

open Critical MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress (magneticExtension)
open Stress.Geometry
open Stress.Multiple.Expansion.Window (Block kelvin)
open Stress.Shear.Net.Window (radial radial_eq mass invert_mass)
open Stress.Insertion.Radial (state flow)
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (plain vacuum)
open Correlation (Plane density inverted charge windows)

variable {K : Kernel 2} {Δ : ℝ}

open Planar.Recovery.Layer.Match.Sphere (rev scale_support kelvin_scale)
open Stress.Multiple.Expansion.Window (placed_window placeTest)
open Stress.Insertion.Radial (flow_symm)

variable {t : Spacing} {P : Block}

theorem remote_place (h : Remote P) (Δ : ℝ) (ht : 1 ≤ t.val) :
    Remote (P.place Δ t 0) := by
  refine ⟨h.compact.place Δ t 0,fun i x hx => ?_⟩
  obtain ⟨y,hy,rfl⟩ := scale_support Δ t (h.compact i) hx
  change 1 < ‖t.val • y‖
  rw [norm_smul,Real.norm_of_nonneg t.property.le]
  exact lt_of_lt_of_le (h.far i hy) (le_mul_of_one_le_left (norm_nonneg _) ht)

theorem exterior_place (h : Stress.Shear.Net.Window.Exterior P) (Δ : ℝ) (ht : 1 ≤ t.val) :
    Stress.Shear.Net.Window.Exterior (P.place Δ t 0) := by
  refine ⟨h.compact.place Δ t 0,fun i x hx => ?_,fun i j hij => Set.disjoint_left.mpr ?_⟩
  · obtain ⟨y,hy,rfl⟩ := scale_support Δ t (h.compact i) hx
    rw [radius_smul t.property.le]
    exact lt_of_lt_of_le (h.outer _ _ hy)
      (le_mul_of_one_le_left (show 0 ≤ radius y from Real.sqrt_nonneg _) ht)
  intro x hx hy
  obtain ⟨y,hy',rfl⟩ := scale_support Δ t (h.compact i) hx
  obtain ⟨z,hz,he⟩ := scale_support Δ t (h.compact j) hy
  have he' := smul_right_injective (M := Point 2) t.property.ne' he
  exact Set.disjoint_left.mp (h.separate hij) hy' (he' ▸ hz)

theorem radial_place (h : Dose.Leg.Geometry K Δ)
    (hp : Stress.Shear.Net.Window.Exterior P) (ht : 1 ≤ t.val) :
    radial K Δ ((P.place Δ t 0).invert Δ) =
      flow (magneticExtension K) Δ t.val⁻¹ (radial K Δ (P.invert Δ)) := by
  rw [radial_eq h.conformal ((exterior_place hp Δ ht).valid Δ),
    radial_eq h.conformal (hp.valid Δ)]
  have he : ((P.place Δ t 0).invert Δ).f = placeTest Δ (rev t) 0 ∘ (P.invert Δ).f :=
    funext fun i => kelvin_scale Δ t (hp.good i)
  rw [he]
  exact placed_window h.conformal h.bounded
    (show (rev t).val ≤ 1 from inv_le_one_of_one_le₀ ht) P.l (hp.valid Δ)

theorem scaled (h : Dose.Leg.Geometry K Δ) {V : Magnetic K Δ}
    (hV : ⟪V,vacuum K Δ⟫_ℝ = 0) (ht : 1 ≤ t.val) :
    Wedge.window K Δ (flow (magneticExtension K) Δ t.val⁻¹ V) =
      (⟪V,radial K Δ (((pair 0).place Δ t 0).invert Δ)⟫_ℝ +
       ⟪V,radial K Δ (((pair 1).place Δ t 0).invert Δ)⟫_ℝ) / 2 := by
  have ht' : Stress.Insertion.Radial.UnitRadius t.val⁻¹ :=
    ⟨inv_pos.mpr t.property,inv_le_one_of_one_le₀ ht⟩
  have hv : ⟪flow (magneticExtension K) Δ t.val⁻¹ V,vacuum K Δ⟫_ℝ = 0 := by
    rw [flow_symm h.conformal h.bounded ht',Dose.Neutral.Dipole.flow_vacuum h ht',hV]
  rw [window h.conformal hv,radial_place h (exterior 0) ht,radial_place h (exterior 1) ht,
    flow_symm h.conformal h.bounded ht',flow_symm h.conformal h.bounded ht']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Detector
end
