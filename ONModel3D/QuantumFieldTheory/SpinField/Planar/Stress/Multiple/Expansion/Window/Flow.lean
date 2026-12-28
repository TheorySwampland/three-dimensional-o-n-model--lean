module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Mode
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Dilation of a smooth magnetic word and the sharp error of any
representative agreeing with a mode on a finite spectral interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter MeasureTheory Stress.Geometry
open Insertion.Radial (Space state Good state_smooth inner_state vector)
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {n : ℕ} {f : Fin n → RealTest}

open Insertion.Radial (BoundedOrbit flow UnitRadius energy flow_vector vector_eq_state Band)
variable {t p d : ℝ} {v w : Space G Δ}

theorem flow_window (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) (l : Fin n → Fin 2) (hf : Valid f) :
    flow G Δ t (window G Δ l f) =
      ∫ y : Config 2 n, (∏ i, f i (y i)) • (energy Δ n t • state G Δ l (t • y)) := by
  rw [window, ← (flow G Δ t).integral_comp_comm (integrable hc l hf)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [map_smul]
  by_cases hy : (∏ i, f i (y i)) = 0
  · simp only [hy, zero_smul]
  have hgood : Good y := hf.good fun i =>
    subset_tsupport _ (Function.mem_support.mpr (Finset.prod_ne_zero_iff.mp hy i (Finset.mem_univ _)))
  have he : state G Δ l y = vector G Δ (hgood.word l) := (vector_eq_state G Δ (hgood.word l)).symm
  rw [he, flow_vector hc hb ht]
  rfl

theorem error (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) (hp : 0 ≤ p) (hv : Mode G Δ d v)
    (hw : w - v ∈ (Band G Δ p)ᗮ) :
    ‖t ^ (-d) • flow G Δ t w - v‖ ≤ t ^ (p - d) * ‖w - v‖ := by
  have he : t ^ (-d) • flow G Δ t (w - v) = t ^ (-d) • flow G Δ t w - v := by
    rw [map_sub, hv t ht, smul_sub, smul_smul, ← Real.rpow_add ht.1,
      neg_add_cancel, Real.rpow_zero, one_smul]
  rw [← he, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),
    show p - d = -d + p by ring, Real.rpow_add ht.1, mul_assoc]
  exact mul_le_mul_of_nonneg_left (orthogonal_decay hc hb hp ht hw) (Real.rpow_nonneg ht.1.le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
