module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Smooth.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Pack.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Regular
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The physical dilation contributes exactly one magnetic power to the
mass of a placed nonnegative probe. -/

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

def probeMass (ψ : RealTest) := ∫ x, ψ x

theorem probeMass_pos (h : Pack.Probe Q ψ) : 0 < probeMass ψ :=
  integral_pos_of_integrable_nonneg_ne_zero ψ.continuous ψ.integrable h.nonneg h.positive.ne'

theorem probeMass_place (ψ : RealTest) (δ : ℝ) (x : Point 2) (r : Spacing) :
    probeMass (placeTest δ r x ψ) = r.val ^ δ * probeMass ψ := by
  have he (y : Point 2) : (Dilation.space r).symm y = r.val⁻¹ • y := rfl
  have hr := r.property
  simp only [probeMass,placeTest_apply,he]
  rw [integral_const_mul,integral_sub_right_eq_self (fun y => ψ (r.val⁻¹ • y)) x,
    Measure.integral_comp_smul volume (fun y => ψ y) r.val⁻¹,Module.finrank_fin_fun,smul_eq_mul]
  norm_num only [show 2+1 = 3 by decide,inv_pow,inv_inv,abs_of_pos (pow_pos hr 3)]
  rw [← mul_assoc,← Real.rpow_natCast r.val 3,← Real.rpow_add hr]
  simp

theorem nonneg_place (h : ∀ z, 0 ≤ ψ z) (δ : ℝ) (x : Point 2) (r : Spacing) (z : Point 2) :
    0 ≤ placeTest δ r x ψ z := by
  rw [placeTest_apply]
  exact mul_nonneg (Real.rpow_nonneg r.property.le _) (h _)

theorem mass_total {n : ℕ} (f : Fin n → RealTest) :
    (∫ y, mass f y) = ∏ j, probeMass (f j) :=
  integral_fin_nat_prod_volume_eq_prod (E := fun _ : Fin n => Point 2) (𝕜 := ℝ)
    (fun i y => f i y)

theorem mass_integrable {n : ℕ} {f : Fin n → RealTest} (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    Integrable (mass f) := by
  have h : HasCompactSupport (mass f) := by
    have he : tsupport (mass f) ⊆ {y | ∀ i, y i ∈ tsupport ⇑(f i)} := by
      have hc := isCompact_pi_infinite (s := fun i => tsupport ⇑(f i)) hf
      refine closure_minimal ?_ hc.isClosed
      intro y hy i
      exact subset_tsupport _ (Function.mem_support.mpr
        (Finset.prod_ne_zero_iff.mp (Function.mem_support.mp hy) i (Finset.mem_univ _)))
    exact (isCompact_pi_infinite (s := fun i => tsupport ⇑(f i)) hf).of_isClosed_subset
      (isClosed_tsupport _) he
  exact Continuous.integrable_of_hasCompactSupport
    (continuous_finsetProd _ fun i _ => (f i).continuous.comp (continuous_apply i)) h

theorem mass_single (φ : RealTest) (X : Config 2 1) :
    mass (fun _ => φ) X = φ (X 0) := Fin.prod_univ_one _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
