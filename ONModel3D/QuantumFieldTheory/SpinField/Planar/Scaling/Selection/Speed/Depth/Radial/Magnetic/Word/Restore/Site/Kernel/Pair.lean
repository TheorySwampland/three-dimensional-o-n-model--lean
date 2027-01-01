module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Kernel.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two smooth reference probes have a normalized pair within a fixed
multiple of inverse distance, including the rounding of the displacement. -/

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

variable {D₀ : ℝ} {u v : Point 2}

theorem distance_pair (hu : radius (u-x) ≤ 1) (hv : radius (v-y) ≤ 1)
    (hx : |radius (x-y) - D₀| ≤ 1) :
    |radius (u-v) - D₀| ≤ 3 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  apply abs_le.mpr
  constructor
  · linarith only [hu,hv,h₁,radius_triangle x u y,radius_triangle u v y,radius_distance_comm u x]
  linarith only [hu,hv,h₂,radius_triangle u x v,radius_triangle x y v,radius_distance_comm v y]

theorem pair_kernel (ho : UnitTwoPoint K δ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hD : 6 ≤ D₀) (hx : |radius (u-v)-D₀| ≤ 3) (i : Fin 2) :
    |D₀^δ*D₀^δ * K 2 ![i,i] ![u,v] - 1| ≤ 192 / D₀ := by
  have hp : 0 < D₀ := by linarith only [hD]
  have hr : 0 < radius (u-v) := by linarith only [hD,(abs_le.mp hx).1]
  have hn : u ≠ v := by
    intro he
    simp [he,QFTInfra.Foundation.radius] at hr
  have h : |radius (u-v)/D₀-1| ≤ 3 / D₀ := by
    rw [div_sub_one hp.ne',abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right hx hp.le
  have hm := Meet.Calibration.kernel (β := 2*δ) (by linarith only [hd])
    (by linarith only [hd']) (h.trans ((div_le_iff₀ hp).mpr (by linarith only [hD])))
  have he : D₀^δ*D₀^δ * K 2 ![i,i] ![u,v] = (radius (u-v)/D₀)^(-(2*δ)) := by
    erw [ho i i u v hn,ite_eq_left rfl,interaction_radius,
      Real.div_rpow hr.le hp.le,Real.rpow_neg hp.le,div_inv_eq_mul,
      ← Real.rpow_add hp,← two_mul,neg_mul,mul_comm]
  rw [he]
  exact hm.trans ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 64)).trans_eq (by ring))

include s in
theorem smooth_pair (ho : UnitTwoPoint K δ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hψ : Pack.Probe Q ψ) (hD : 6 ≤ D₀) (hx : |radius (x-y)-D₀| ≤ 1) (i : Fin 2) :
    |(∫ ω, smooth ψ δ D₀ x unit i ω * smooth ψ δ D₀ y unit i ω ∂μ.toMeasure) - 1| ≤
      192 / D₀ := by
  have hp : 0 < D₀ := by linarith only [hD]
  have h := smooth_estimate s hψ ![i,i] ![x,y] (fun _ => unit)
    (D := fun _ => D₀) (fun _ => hp) (ε := 192 / D₀) (Y₀ := 1)
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,weightedKernel] at h
  apply h
  intro X hX
  have he : X = ![X 0,X 1] := by
    funext j
    fin_cases j <;> rfl
  exact (congrArg (fun Z => |D₀^δ * D₀^δ * K 2 ![i,i] Z - 1|) he).trans_le
    (pair_kernel ho hd hd' hD (distance_pair (hX 0) (hX 1) hx) i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
