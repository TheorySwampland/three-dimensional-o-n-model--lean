module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Smooth.Pivot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Smooth.Calibrate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Separate the prescribed point units from the probability weights of the
smooth compact tests. This works for independently chosen mesh sizes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry (interaction_radius radius_smul radius_pos)
open Critical.Interaction (Kernel UnitTwoPoint)
open Insertion.Radial (state Good inv_radius axisTime radius_axisTime)
open Chain.Scale.Report.Gain.Joining
open Spherical (Hall Data)
open Network.Diagram (radius_triangle radius_distance_comm)
open scoped RealInnerProductSpace Topology Classical

variable {μ : FieldLaw 2} {K : Kernel 2} {δ L : ℝ} {i : Fin 2}
    {x y : Point 2} {X Y : Config 2 1} (s : Data μ K δ)

open Recovery.Layer.Match
open Multiple.Expansion.Window (Valid placeTest placeTest_apply placeTest_support placeTest_compact window)
open Shear.Net.Window (mass)
variable {ψ φ : RealTest} {Q : FieldLaw 2} {r : Spacing}

open Spherical.Cell (spin)
open Finset
variable {n : ℕ} {d : Fin n → Fin 2} {r₀ : Fin n → Spacing}
    {x₀ : Config 2 n} {D : Fin n → ℝ} {Y₀ ε : ℝ}

def coefficient (δ : ℝ) (ψ : RealTest) (r : Spacing) := (r.val^δ * probeMass ψ)⁻¹

def windows (δ : ℝ) (ψ : RealTest) (x : Config 2 n) (r : Fin n → Spacing) (j : Fin n) :=
  placeTest δ (r j) (x j) ψ

def weights (δ : ℝ) (ψ : RealTest) (x : Config 2 n) (r : Fin n → Spacing) (X : Config 2 n) :=
  (∏ j, coefficient δ ψ (r j)) * mass (windows δ ψ x r) X

theorem windows_compact (hψ : Pack.Probe Q ψ) (δ : ℝ) (x : Config 2 n)
    (r : Fin n → Spacing) (j : Fin n) : HasCompactSupport ⇑(windows δ ψ x r j) :=
  placeTest_compact δ _ _ hψ.compact

theorem weights_integrable (hψ : Pack.Probe Q ψ) (δ : ℝ) (x : Config 2 n) (r : Fin n → Spacing) :
    Integrable (weights δ ψ x r) :=
  (mass_integrable (windows_compact hψ δ x r)).const_mul _

theorem weights_nonneg (hψ : Pack.Probe Q ψ) (δ : ℝ) (x : Config 2 n) (r : Fin n → Spacing)
    (X : Config 2 n) : 0 ≤ weights δ ψ x r X := by
  refine mul_nonneg (prod_nonneg fun j _ => inv_nonneg.mpr ?_) (prod_nonneg fun j _ => ?_)
  · exact mul_nonneg (Real.rpow_nonneg (r j).property.le _) (probeMass_pos hψ).le
  exact nonneg_place hψ.nonneg _ _ _ _

theorem weights_total (hψ : Pack.Probe Q ψ) (δ : ℝ) (x : Config 2 n) (r : Fin n → Spacing) :
    (∫ X, weights δ ψ x r X) = 1 := by
  unfold weights
  rw [integral_const_mul,mass_total,← prod_mul_distrib]
  refine prod_eq_one fun j _ => ?_
  rw [windows,probeMass_place,coefficient]
  exact inv_mul_cancel₀ (mul_pos (Real.rpow_pos_of_pos (r j).property _) (probeMass_pos hψ)).ne'

theorem weights_support (hψ : Pack.Probe Q ψ) {X : Config 2 n}
    (hx : weights δ ψ x₀ r₀ X ≠ 0) (j : Fin n) :
    radius (X j-x₀ j) ≤ (r₀ j).val := by
  have h := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx) j (mem_univ _)
  exact probe_support hψ δ (subset_tsupport _ (Function.mem_support.mpr h))

theorem smooth_apply (ψ : RealTest) (δ : ℝ) (x : Point 2) (r : Spacing)
    {D : ℝ} (hD : 0 < D) (i : Fin 2) (ω : Field 2) :
    smooth ψ δ D x r i ω =
      D^δ * coefficient δ ψ r * spin (placeTest δ r x ψ) i ω := by
  rw [smooth,Pi.smul_apply,smul_eq_mul,Real.div_rpow hD.le r.property.le,
    coefficient,div_div,div_eq_mul_inv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
