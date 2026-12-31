module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Match the continuum patch to the observable of the fine field.
The weight factors exactly cancel the dimension in the sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh

open Finset MeasureTheory Critical StatisticalMechanics Filter
open QFTInfra.Foundation (Point)
open Recovery.Layer.Match.Pack (Probe)
open Recovery.Layer.Band.Tree (combine width_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Division (center)
open Noise (Window capacity leg)
open scoped Classical

variable {ψ f : RealTest} {Q : FieldLaw 2}

def weight (h : ℝ) (ψ f : RealTest) (n : ℕ) (i : Site) :=
  capacity n h (f (center n i)/mass ψ)

theorem windows (hψ : Probe Q ψ) (hf : HasCompactSupport ⇑f) (M : ℕ) (h : ℝ) :
    ∃ K ≥ (0:ℝ), ∀ n, Window (sites M n f) (weight h ψ f n) (combine M n) h K := by
  obtain ⟨B,hB,hb⟩ := bound hf
  have hm := mesh_pos M
  have hp := mass_pos hψ
  refine ⟨(B/mass ψ)*(width M:ℝ)^3/(width M:ℝ)^h,by positivity,fun n =>
    ⟨filter_subset _ _,fun i _ => ?_⟩⟩
  have hn := mesh_pos n
  rw [weight,capacity,abs_mul,abs_div,abs_div,abs_of_pos hp,
    abs_of_pos (pow_pos hn 3),abs_of_pos (Real.rpow_pos_of_pos hn h)]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (hb _) hp.le) (by positivity)) (by positivity)).trans_eq ?_
  rw [capacity,width_combine,Nat.cast_mul,Real.mul_rpow hn.le hm.le,mul_pow]
  have ht := Real.rpow_pos_of_pos hm h
  field_simp

theorem drawn (M n : ℕ) (ψ f : RealTest) (h : ℝ) (j : Fin 2) (ω : Field 2) :
    leg h n ψ j (sites M n f) (weight h ψ f n) ω - ω (componentTest j f) =
      ω (componentTest j (patch M n ψ f - f)) := by
  change _ - Critical.component (N := 2) j ω f = Critical.component (N := 2) j ω (patch M n ψ f - f)
  rw [map_sub]
  refine congrArg (· - _) ?_
  rw [patch,map_sum,leg]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,weight,capacity]
  change _ * (((width n:ℝ)^3/(width n:ℝ)^h) * Critical.component (N := 2) j ω (cell ψ n i)) =
    _ * Critical.component (N := 2) j ω (cell ψ n i)
  have hn := mesh_pos n
  have ht := Real.rpow_pos_of_pos hn h
  field_simp


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh
end
