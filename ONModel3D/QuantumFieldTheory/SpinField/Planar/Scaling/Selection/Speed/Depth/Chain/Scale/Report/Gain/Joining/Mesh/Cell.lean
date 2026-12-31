module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Pack.Probe
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A probe on a single lattice cell. Its total mass is the cell
volume times the unscaled mass. Two different probes have disjoint
supports at all positive mesh sizes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh

open Finset MeasureTheory Critical StatisticalMechanics Filter Scaling
open QFTInfra.Foundation (Point)
open Recovery.Layer.Match.Pack (Probe)
open Recovery.Letter.Restart (wide)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Division (center)
open scoped Classical

variable {ψ : RealTest} {Q : FieldLaw 2} {n : ℕ} {i j : Site} {x : Point 2}

def mass (ψ : RealTest) := ∫ x, ψ x

theorem mass_pos (h : Probe Q ψ) : 0 < mass ψ :=
  integral_pos_of_integrable_nonneg_ne_zero ψ.continuous ψ.integrable h.nonneg h.positive.ne'

def cell (ψ : RealTest) (n : ℕ) (i : Site) :=
  Dilation.probe (wide n) ((SchwartzMap.compSubConstCLM ℝ (embed i)) ψ)

theorem cell_apply (ψ : RealTest) (n : ℕ) (i : Site) (x : Point 2) :
    cell ψ n i x = ψ ((width n:ℝ) • x - embed i) := rfl

theorem cell_integral (ψ : RealTest) (n : ℕ) (i : Site) :
    (∫ x, cell ψ n i x) = ((width n:ℝ)⁻¹)^3*mass ψ := by
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  simp_rw [cell_apply]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun x => ψ (x - embed i)) (width n:ℝ)
    (hR := (mesh_pos n).le),hd,integral_sub_right_eq_self,smul_eq_mul,inv_pow]
  rfl

theorem cell_near (h : Probe Q ψ) (hx : cell ψ n i x ≠ 0) :
    dist x (center n i) < (width n:ℝ)⁻¹ := by
  have h₀ : ‖(width n:ℝ) • x - embed i‖ < 1/4 :=
    lt_of_not_ge fun hn => hx (h.margin _ hn)
  have hp := mesh_pos n
  have he : (width n:ℝ)*dist x (center n i) = ‖(width n:ℝ) • x - embed i‖ := by
    rw [dist_eq_norm]
    conv_lhs => rw [← Real.norm_of_nonneg hp.le,← norm_smul,smul_sub,center,smul_inv_smul₀ hp.ne']
  rw [← mul_lt_mul_iff_right₀ hp,mul_inv_cancel₀ hp.ne',he]
  exact h₀.trans (by norm_num)

theorem unique (h : Probe Q ψ) (hi : cell ψ n i x ≠ 0) (hj : cell ψ n j x ≠ 0) : i = j := by
  by_contra he
  have hb (i : Site) (h₀ : cell ψ n i x ≠ 0) : dist ((width n:ℝ) • x) (embed i) < 1/4 := by
    rw [dist_eq_norm]
    exact lt_of_not_ge fun hn => h₀ (h.margin _ hn)
  have h₁ := dist_triangle (embed i) ((width n:ℝ) • x) (embed j)
  rw [dist_comm (embed i) ((width n:ℝ) • x)] at h₁
  linarith only [away he,h₁,hb i hi,hb j hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh
end
