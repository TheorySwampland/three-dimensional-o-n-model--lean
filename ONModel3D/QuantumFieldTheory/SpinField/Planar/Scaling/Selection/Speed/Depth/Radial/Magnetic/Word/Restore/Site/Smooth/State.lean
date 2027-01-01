module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Region.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! For two interior one-point states of one color, inversion turns the unit
two-point law into a Gram entry within quadratic error of one. -/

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

def stateAt (K : Kernel 2) (δ : ℝ) (i : Fin 2) (X : Config 2 1) : Hall K δ :=
  state (magneticExtension K) δ (fun _ => i) X

theorem good_single (hx : X 0 ≠ 0) (hr : radius (X 0) < 1) : Good X := by
  refine ⟨fun _ _ _ => Subsingleton.elim _ _,fun j => ?_,fun j => ?_⟩
  · rw [Subsingleton.elim j 0]
    exact hx
  rw [Subsingleton.elim j 0]
  exact hr

theorem append_point {α : Type} (a b : Fin 1 → α) : Fin.append a b = ![a 0,b 0] := by
  funext j
  fin_cases j <;> rfl

include s in
theorem state_paired (hu : UnitTwoPoint K δ) (hx : Good X) (hy : Good Y) (i : Fin 2) :
    ⟪stateAt K δ i X,stateAt K δ i Y⟫ =
      (radius (X 0) * radius (inversion (X 0) - Y 0)) ^ (-(2*δ)) := by
  have h₀ := radius_pos (hx.2.1 0)
  have hn : inversion (X 0) ≠ Y 0 := by
    have hv : 1 < radius (inversion (X 0)) := by
      rw [inv_radius (hx.2.1 0)]
      exact (one_lt_inv₀ h₀).mpr (hx.2.2 0)
    exact ne_of_apply_ne radius (ne_of_gt ((hy.2.2 0).trans hv))
  rw [stateAt,stateAt,Insertion.Radial.inner_state s.conformal _ hx _ hy,
    Insertion.Radial.pairing,Insertion.Radial.spin,magneticExtension_spin]
  change (∏ j, radius (X j)^(2*δ))⁻¹ * K 2
    (Fin.append (fun _ : Fin 1 => i) (fun _ : Fin 1 => i))
    (Fin.append (inversion ∘ X) Y) = _
  rw [Fin.prod_univ_one,append_point,append_point,Function.comp_apply]
  erw [hu i i _ _ hn,ite_eq_left rfl]
  rw [Real.mul_rpow h₀.le (radius_pos (sub_ne_zero.mpr hn)).le,
    Real.rpow_neg h₀.le,neg_mul,interaction_radius]

theorem inverted_distance (hx : x ≠ 0) (y : Point 2) :
    |radius x * radius (inversion x - y) - 1| ≤ radius x * radius y := by
  have h₁ := radius_triangle (inversion x) y 0
  have h₂ := radius_triangle (inversion x) 0 y
  rw [sub_zero,sub_zero,inv_radius hx] at h₁
  rw [sub_zero,radius_distance_comm 0,sub_zero,inv_radius hx] at h₂
  have hp := radius_pos hx
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left h₁ hp.le,mul_inv_cancel₀ hp.ne']
  linarith only [mul_le_mul_of_nonneg_left h₂ hp.le,mul_inv_cancel₀ hp.ne']

include s in
theorem state_close (hu : UnitTwoPoint K δ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hx : Good X) (hy : Good Y) (hl : L ≤ 1/2)
    (ha : radius (X 0) ≤ L) (hb : radius (Y 0) ≤ L) (i : Fin 2) :
    |⟪stateAt K δ i X,stateAt K δ i Y⟫ - 1| ≤ 64 * L^2 := by
  have hp := (radius_pos (hx.2.1 0)).le
  have hq := (radius_pos (hy.2.1 0)).le
  have hc := (inverted_distance (hx.2.1 0) (Y 0)).trans
    ((mul_le_mul ha hb hq (hp.trans ha)).trans_eq (sq _).symm)
  rw [state_paired s hu hx hy]
  exact (Meet.Calibration.kernel (β := 2*δ) (by linarith only [hd]) (by linarith only [hd'])
    (hc.trans (by linarith only [pow_le_pow_left₀ (hp.trans ha) hl 2]))).trans
      (mul_le_mul_of_nonneg_left hc (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
