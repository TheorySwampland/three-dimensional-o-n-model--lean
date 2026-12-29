module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window.Basic
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FinCases

/-! The one-leg window reads its total mass against the unit
magnetic state. In particular this coefficient has no dependence
on the position of the leg within the punctured unit ball. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby

open Critical
open Critical.Interaction hiding radius
open Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial (Good state vector vector_eq_state inv_ne inv_radius)
open Stress.Fusion.Odd
open Stress.Multiple.Expansion.Window (Valid window window_inner)
open Thermal.Dose.Leg (Geometry)
open scoped Topology RealInnerProductSpace Classical
open Stress.Geometry

variable {K : Kernel 2} {Δ : ℝ}

theorem one_point (h : Geometry K Δ) {x : Config 2 1} (hx : Good x) :
    ⟪state (magneticExtension K) Δ (fun _ : Fin 1 => 0) x, Magnet.state K Δ 0⟫ = 1 := by
  let v := hx.word (fun _ => 0)
  have he : ⟪vector (magneticExtension K) Δ v, Magnet.state K Δ 0⟫ =
      (v.scale Δ)⁻¹ * Stress.Fusion.Odd.Layer.readZero K v 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.inner (𝕜 := ℝ) (h.limit 0)) (h.read 0 v)
  rw [vector_eq_state] at he
  refine he.trans ?_
  have hs : v.scale Δ = radius (x 0) ^ (2*Δ) := by
    change (∏ i : Fin 1, radius (x i) ^ (2*Δ)) = _
    rw [Fin.prod_univ_one]
  have hl : Fin.append (fun _ : Fin 1 => (0:Fin 2)) (fun _ : Fin 1 => (0:Fin 2)) =
      ![0,0] := by funext i; fin_cases i <;> rfl
  have hp : Fin.append (fun i : Fin 1 => inversion (x i)) (fun _ : Fin 1 => (0 : Point 2)) =
      ![inversion (x 0),0] := by funext i; fin_cases i <;> rfl
  have hu : Stress.Fusion.Odd.Layer.readZero K v 0 =
      radius (inversion (x 0)) ^ (-2*Δ) := by
    change K 2 (Fin.append (fun _ : Fin 1 => (0:Fin 2)) (fun _ : Fin 1 => 0))
      (Fin.append (fun i => inversion (x i)) (fun _ : Fin 1 => 0)) = _
    erw [hl,hp,h.pair 0 0 _ _ (inv_ne (hx.2.1 0)),sub_zero,ite_eq_left rfl]
    rfl
  have h₀ := radius_pos (hx.2.1 0)
  rw [hs,hu,inv_radius (hx.2.1 0),Real.inv_rpow h₀.le,neg_mul,Real.rpow_neg h₀.le,inv_inv]
  exact inv_mul_cancel₀ (Real.rpow_pos_of_pos h₀ _).ne'

theorem one_window (h : Geometry K Δ) {f : Fin 1 → RealTest} (hf : Valid f) :
    ⟪window (magneticExtension K) Δ (fun _ : Fin 1 => 0) f, Magnet.state K Δ 0⟫ =
      ∫ y, f 0 y := by
  rw [window_inner h.conformal _ hf]
  refine Eq.trans ?_ ((integral_fin_nat_prod_volume_eq_prod (E := fun _ => Point 2)
    (fun i => ⇑(f i))).trans (Fin.prod_univ_one _))
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  by_cases hy : (∏ i, f i (y i)) = 0
  · rw [hy,zero_mul]
  have hs := hf.good (x := y) (fun i => subset_tsupport _
    (Finset.prod_ne_zero_iff.mp hy i (Finset.mem_univ i)))
  rw [one_point h hs,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby
