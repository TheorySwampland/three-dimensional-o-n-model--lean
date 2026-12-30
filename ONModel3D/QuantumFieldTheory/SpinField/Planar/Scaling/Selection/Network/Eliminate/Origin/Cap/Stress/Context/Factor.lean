module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Stage
import Mathlib.Tactic.Ring

/-! Scale factors for a frame containing one or two small tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension magneticExtension_spin)
open Planar.Stress.Insertion.Radial (Space Primary Eigen Good Word vector vector_eq_state)
open Planar.Stress.Insertion.Radial.Mirror (evaluate evaluate_smooth active values active_entry)
open Planar.Stress.WardFlux
open Planar.Stress.WardFlux.Single
open Planar.Stress.Visible.Spin (Family)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology ContDiff RealInnerProductSpace

variable {n : ℕ} {Δ a d e : ℝ} {W : Fin 3 → Fin 3 → Table} {Λ : Table →ₗ[ℝ] ℝ}

/-- The energy of a field or a stress entry. -/
def markEnergy (Δ : ℝ) : Mark → ℝ
  | .inl _ => Δ
  | .inr _ => 3

theorem stretch_seed (hd : 0 < d) (ha : 0 < a) (μ : Mark) :
    stretch Δ d (seed Δ W a μ) = d^(markEnergy Δ μ) • seed Δ W (d*a) μ := by
  cases μ with
  | inl l =>
    rw [seed,stretch,push_leg,smul_zero]
    rfl
  | inr j => exact stretch_scaled hd ha _

theorem stretch_place (d : ℝ) (v : Point 2) (Y : Table) :
    stretch Δ d (place v Y) = place (d • v) (stretch Δ d Y) := by
  rw [stretch,place,place,push_push,push_push]
  have h : ((fun x : Point 2 => d • x) ∘ fun x => x + v) = ((fun x => x + d • v) ∘ fun x => d • x) :=
    funext fun _ => smul_add d _ _
  simp only [h,one_mul,mul_one]

/-- The functional which reads the remaining marks at their outer scale. -/
def view (Λ : Table →ₗ[ℝ] ℝ) (Δ : ℝ) (W : Fin 3 → Fin 3 → Table)
    (η : Fin n → Mark) (z : Config 2 n) (x : Point 2) (d a : ℝ) : Table →ₗ[ℝ] ℝ :=
  focus Λ (x - d • base) (array Δ W (fun _ => a) η z)

theorem view_single (η : Fin n → Mark) (z : Config 2 n) (x v : Point 2) (hd : 0 < d)
    (ha : 0 < a) (μ : Mark) :
    view Λ Δ W η z x d a (stretch Δ d (place v (seed Δ W a μ))) =
    d^(markEnergy Δ μ) * Λ (array Δ W (Fin.cons (d*a) fun _ => a) (Fin.cons μ η)
      (Fin.cons (frameMap x d v) z)) := by
  rw [view,focus_apply,stretch_place,stretch_seed hd ha,map_smul,map_smul,place_place,
    smul_mul_assoc,map_smul,smul_eq_mul,array_cons,frameMap_add]

theorem view_pair (η : Fin n → Mark) (z : Config 2 n) (x : Point 2) (v : ℝ → Point 2)
    (hd : 0 < d) (ha : 0 < a) (he : 0 < e) (μ : Mark) (i j : Fin 3) (q : Panel) :
    view Λ Δ W η z x d a (stretch Δ d (place q.2 (scaled Δ e (W i j)) *
      place (v q.1) (seed Δ W a μ))) =
      d^(markEnergy Δ μ)*d^3 * Λ (array Δ W (stamp n d (a,e)) (tagPair μ η i j) (stage x z d v q)) := by
  rw [view,focus_apply,map_mul (stretch Δ d),stretch_place,stretch_place,stretch_scaled hd he,stretch_seed hd ha]
  simp only [map_smul,map_mul,place_place,mul_smul_comm,smul_mul_assoc,smul_eq_mul]
  rw [stamp,tagPair,stage,array_cons,array_cons,frameMap_add,frameMap_add]
  simp only [seed,Real.rpow_ofNat,mul_assoc]

theorem view_packet (η : Fin n → Mark) (z : Config 2 n) (x : Point 2) (v : ℝ → Point 2)
    (c : Panel → Fin 3 → Fin 3 → ℝ) (hd : 0 < d) (ha : 0 < a) (he : 0 < e) (μ : Mark) (q : Panel) :
    view Λ Δ W η z x d a (stretch Δ d (packet Δ W v c (seed Δ W a μ) e q)) =
      d^(markEnergy Δ μ)*d^3 * panelWork c
        (fun i j q => Λ (array Δ W (stamp n d (a,e)) (tagPair μ η i j) (stage x z d v q))) q := by
  simp only [packet,panelWork,map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [view_pair η z x v hd ha he μ i j q]
  exact mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
