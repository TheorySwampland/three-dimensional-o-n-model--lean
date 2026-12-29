module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Unity.Bump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Place
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Channel
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Ring

/-! Smooth translates at the stated finite grid scale. The primary
scaling factor cancels in the ordinary partition weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Unity

open Critical Filter QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Multiple.Expansion.Window (placeTest placeTest_apply placeTest_support placeTest_compact)
open scoped Topology

def mesh (N : ℕ) : Spacing := ⟨1/(2*(N:ℝ)+1),by
  change 0 < 1/(2*(N:ℝ)+1)
  positivity⟩

theorem mesh_tendsto : Tendsto (fun N => (mesh N).val) atTop (𝓝 0) := by
  refine squeeze_zero (fun N => (mesh N).property.le) (fun N => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) N])

def center (L N : ℕ) (i : Site) : Point 2 := (mesh N).val • ((L:ℝ) • embed i)

def piece (Δ : ℝ) (L N : ℕ) (i : Site) (ψ : RealTest) : RealTest :=
  (mesh N).val^(3-Δ) • placeTest Δ (mesh N) (center L N i) ψ

theorem piece_apply (Δ : ℝ) (L N : ℕ) (i : Site) (ψ : RealTest) (y : Point 2) :
    piece Δ L N i ψ y = ψ ((mesh N).val⁻¹ • y - (L:ℝ) • embed i) := by
  rw [piece,smul_apply,smul_eq_mul,placeTest_apply,← mul_assoc,
    ← Real.rpow_add (mesh N).property,show 3-Δ+(Δ-3) = 0 by ring,Real.rpow_zero,one_mul]
  change ψ ((mesh N).val⁻¹ • (y - center L N i)) = _
  rw [smul_sub,center,inv_smul_smul₀ (mesh N).property.ne']

def approx (Δ : ℝ) (L N : ℕ) (ψ f : RealTest) : RealTest :=
  ∑ i ∈ box N, f (center L N i) • piece Δ L N i ψ

theorem approx_apply (Δ : ℝ) (L N : ℕ) (ψ f : RealTest) (y : Point 2) :
    approx Δ L N ψ f y =
      ∑ i ∈ box N, f (center L N i) * ψ ((mesh N).val⁻¹ • y - (L:ℝ) • embed i) := by
  simp only [approx,sum_apply,smul_apply,smul_eq_mul,piece_apply]

theorem center_norm (L N : ℕ) (i : Site) : ‖center L N i‖ = (mesh N).val * (L:ℝ) * ‖i‖ := by
  rw [center,norm_smul,norm_smul,Real.norm_of_nonneg (mesh N).property.le,
    Real.norm_of_nonneg (Nat.cast_nonneg L), mul_assoc]
  rw [show ‖embed i‖ = ‖i‖ from Stress.Fixed.Construction.Mesh.Grid.norm_embed i]

theorem weight_local {L N : ℕ} {i : Site} {ψ : RealTest} {y : Point 2}
    (hψ : tsupport ⇑ψ ⊆ {x | ‖x‖ ≤ 5*(L:ℝ)})
    (hw : ψ ((mesh N).val⁻¹ • y - (L:ℝ) • embed i) ≠ 0) :
    dist y (center L N i) ≤ 5*(L:ℝ)*(mesh N).val := by
  have hy := hψ (subset_tsupport ⇑ψ hw)
  change ‖(mesh N).val⁻¹ • y - (L:ℝ) • embed i‖ ≤ 5*(L:ℝ) at hy
  rw [← inv_smul_smul₀ (mesh N).property.ne' ((L:ℝ) • embed i),← center,
    ← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (mesh N).property.le),
    inv_mul_eq_div] at hy
  rw [dist_eq_norm]
  exact (div_le_iff₀ (mesh N).property).mp hy

theorem piece_support {L N : ℕ} {i : Site} {ψ : RealTest}
    (hψ : tsupport ⇑ψ ⊆ {x | ‖x‖ ≤ 5*(L:ℝ)}) (Δ : ℝ) :
    tsupport ⇑(piece Δ L N i ψ) ⊆ Metric.closedBall (center L N i) (5*(L:ℝ)*(mesh N).val) := by
  refine closure_minimal (fun y hy => Metric.mem_closedBall.mpr ?_) Metric.isClosed_closedBall
  exact weight_local hψ (by simpa only [Function.mem_support,piece_apply] using hy)

theorem mesh_bounds {N : ℕ} (hN : 60 ≤ N) :
    (mesh N).val ≤ 1/120 ∧ 3/8 ≤ (mesh N).val * (N:ℝ) := by
  have hN' : (60:ℝ) ≤ N := by exact_mod_cast hN
  have hd : 0 < 2*(N:ℝ)+1 := by positivity
  change 1/(2*(N:ℝ)+1) ≤ 1/120 ∧ 3/8 ≤ (1/(2*(N:ℝ)+1))*(N:ℝ)
  refine ⟨div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith),?_⟩
  rw [div_mul_eq_mul_div,one_mul]
  exact (le_div_iff₀ hd).mpr (by linarith)

theorem pieces_supported {L : ℕ} (ψ : RealTest)
    (hψ : tsupport ⇑ψ ⊆ {x | ‖x‖ ≤ 5*(L:ℝ)}) (Δ : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ i ∈ box N,
      tsupport ⇑(piece Δ L N i ψ) ⊆ {y | ‖y‖ ≤ 2*(L:ℝ)} := by
  filter_upwards [eventually_ge_atTop (60:ℕ)] with N hN i hi y hy
  have hn : (mesh N).val * (N:ℝ) ≤ 1/2 := by
    change (1/(2*(N:ℝ)+1))*(N:ℝ) ≤ 1/2
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hc : ‖center L N i‖ ≤ (L:ℝ)/2 := by
    rw [center_norm]
    calc
      (mesh N).val * (L:ℝ) * ‖i‖ = (L:ℝ) * ((mesh N).val * ‖i‖) := by ring
      _ ≤ (L:ℝ) * (1/2) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (mem_box_norm.mp hi) (mesh N).property.le).trans hn)
        (Nat.cast_nonneg L)
      _ = (L:ℝ)/2 := by ring
  have hd := Metric.mem_closedBall.mp (piece_support hψ Δ hy)
  rw [dist_eq_norm] at hd
  have ht := mul_le_mul_of_nonneg_left (mesh_bounds hN).1 (show 0 ≤ 5*(L:ℝ) by positivity)
  exact (norm_le_norm_sub_add y (center L N i)).trans (by linarith only [hc,hd,ht,Nat.cast_nonneg (α := ℝ) L])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Unity
end
