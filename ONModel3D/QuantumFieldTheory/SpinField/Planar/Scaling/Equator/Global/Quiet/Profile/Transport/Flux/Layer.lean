module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Flux.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Product
import Mathlib.Tactic.Ring

/-! Each error root and its marked point are read on
disjoint local walls. A fixed physical volume pays for
the number of possible roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Selection.Observation.Estimate.Discrete.Common
open Displacement (step)
open Response (mesh mesh_val)
open Selection.Speed (spacing)
open QFTInfra.LatticeMaximalCorrelation (shift)
open OrderedPhase.Wick (axisDerivative)
open Insertion (Frame)
open Rigid.Special.WallFilter
open Real (exp)

variable {F : Frame} {n : ℕ} {i : Fin 3} {u K : ℝ} {U : Raw}
open Rigid.Special.Source.Flux (layer_price)
open Thermal.Exclusion.Wall.Prediction (Pin pin)
variable {r : ℕ} {P C H B e : ℝ} {X Y : Observable} {s : Stream i}

theorem bounded_layer (hx : IsBoundedObservable X) (r : ℕ) (w : Site → ℝ) :
    IsBoundedObservable (Count.layer r w X) :=
  .finsetSum _ (fun a => (hx.translate a).smul (w a)) _

theorem marked_layer (h : Aligned F u n) (hC : 0 < C) (hc : Pin C)
    (hr : 4096 * Count.inner (exp F.t) u ≤ r)
    (hx : IsBoundedObservable X)
    (hs : DependsOn X (box (Count.inner (exp F.t) u) : Set Site))
    (hp : u^3 * prediction X (Count.inner (exp F.t) u) ≤ P)
    (hy : IsBoundedObservable Y)
    (ht : DependsOn Y (box (Count.inner (exp F.t) u) : Set Site))
    (hb : prediction Y (Count.inner (exp F.t) u) ≤ B)
    {w : Site → ℝ} (hH : 0 ≤ H) (hw : ∀ a, |w a| ≤ H * volumeWeight F) :
    prediction (Count.layer (Count.inner (exp F.t) u) w X * Y) r ≤
      C^2 * (Count.volumeCost * H * P) * B := by
  have hd := Count.volumeCost_pos
  have hP := (mul_nonneg (pow_nonneg h.pos.le _) (prediction_nonneg ..)).trans hp
  refine (layer_price hC hc (Count.inner_bounds h.large).1 hr hx hy hs ht w).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)) hb (prediction_nonneg ..)
      (by positivity))
  refine (Count.charge_le (Real.exp_pos _) h.large hH (fun a _ => hw a) X).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hp (by positivity :
    0 ≤ Count.volumeCost * H))
  ring

def tensorCost (F : Frame) (n : ℕ) (K : ℝ) :=
  (ratio (spacing F.t) n)⁻¹ * (K*(n:ℝ)⁻¹)

theorem tensorCost_nonneg (F : Frame) (n : ℕ) (hK : 0 < K) : 0 ≤ tensorCost F n K :=
  mul_nonneg (inv_pos.mpr (ratio_pos ..)).le (by positivity)

theorem marked_tensor (h : Aligned F u n) (hC : 0 < C) (hc : Pin C)
    (hr : 4096 * Count.inner (exp F.t) u ≤ r)
    (hK : 0 < K) (hw : s.Control K)
    (hU : Insertion.Entries (exp F.t) u P (Count.corrected (spacing F.t) U F.A))
    (hy : IsBoundedObservable Y)
    (ht : DependsOn Y (box (Count.inner (exp F.t) u) : Set Site))
    (hb : prediction Y (Count.inner (exp F.t) u) ≤ B) :
    IsBoundedObservable (differenceFlux F u s n U * Y) ∧
      prediction (differenceFlux F u s n U * Y) r ≤
        9 * (C^2 * (Count.volumeCost * tensorCost F n K * P) * B) := by
  let l := Count.inner (exp F.t) u
  let X (j a) := Count.layer l (discrepancy F s n a j)
    (Count.corrected (spacing F.t) U F.A a j) * Y
  have hm (j a) : IsBoundedObservable (X j a) :=
    (bounded_layer (hU.scalar a j).bounded _ _).mul hy
  simp only [differenceFlux,Finset.sum_mul]
  refine ⟨.finsetSum _ (fun j => .finsetSum _ (hm j) _) _,
    (prediction_finsetSum_le r _ (fun j => .finsetSum _ (hm j) _) _).trans ?_⟩
  have h₁ (j) := (prediction_finsetSum_le r _ (hm j) Finset.univ).trans
    (Finset.sum_le_sum fun a _ => marked_layer h hC hc hr (hU.scalar a j).bounded
      (hU.support a j) (hU.price a j) hy ht hb (tensorCost_nonneg F n hK)
      (discrepancy_le h hw a j))
  refine (Finset.sum_le_sum (s := Finset.univ) fun j _ => h₁ j).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
