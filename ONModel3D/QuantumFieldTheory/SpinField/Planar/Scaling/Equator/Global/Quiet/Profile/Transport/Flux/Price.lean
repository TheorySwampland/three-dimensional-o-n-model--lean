module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Flux.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Mesh
import Mathlib.Tactic.Ring

/-! The divergence is already small at the shared wall.
Consequently the marked translation can use the original
radial cutoff and the scalar-corrected physical tensor. -/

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

theorem marked_change (h : Aligned F u n) (hC : 0 < C) (hc : Pin C)
    (hr : 4096 * Count.inner (exp F.t) u ≤ r) (hK : 0 < K) (hw : s.Control K)
    (hF : Count.Prepared (exp F.t) u H e F.A F.defect)
    (hy : IsBoundedObservable Y)
    (ht : DependsOn Y (box (Count.inner (exp F.t) u) : Set Site))
    (hb : prediction Y (Count.inner (exp F.t) u) ≤ B) :
    IsBoundedObservable (changeFlux F u s n * Y) ∧
      prediction (changeFlux F u s n * Y) r ≤
        3 * (C^2 * (Count.volumeCost * (K+1) * e) * B) := by
  let l := Count.inner (exp F.t) u
  let X (j) := Count.layer l (change F u s n j) (F.defect j) * Y
  have hm (j) : IsBoundedObservable (X j) :=
    (bounded_layer (hF.vector j).bounded _ _).mul hy
  have he (j) : u^3 * prediction (F.defect j) l ≤ e :=
    (mul_le_of_le_one_left (prediction_nonneg ..)
      (pow_le_one₀ h.pos.le hF.radius.2)).trans
      ((Finset.single_le_sum (f := fun j => prediction (F.defect j) l)
        (fun _ _ => prediction_nonneg ..) (Finset.mem_univ j)).trans hF.error)
  rw [changeFlux,Finset.sum_mul]
  refine ⟨.finsetSum _ hm _,(prediction_finsetSum_le r _ hm _).trans ?_⟩
  refine (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    marked_layer h hC hc hr (hF.vector j).bounded (hF.inner_vector j)
      (he j) hy ht hb (by positivity : 0 ≤ K+1) (change_le h hw j)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

def fluxPrice (F : Frame) (n : ℕ) (C K P e B : ℝ) :=
  9 * (C^2 * (Count.volumeCost * tensorCost F n K * P) * B) +
  3 * (C^2 * (Count.volumeCost * (K+1) * e) * B)

theorem flux_price (h : Aligned F u n) (hC : 0 < C) (hc : Pin C)
    (hr : 4096 * Count.inner (exp F.t) u ≤ r) (hK : 0 < K) (hw : (stream i).Control K)
    (hF : Count.Prepared (exp F.t) u H e F.A F.defect)
    (hU : Insertion.Entries (exp F.t) u P (Count.corrected (spacing F.t) U F.A))
    (hV : F.V = vector (spacing F.t) U) (hs : ∀ σ, (U σ).IsSymm)
    (hy : IsBoundedObservable Y)
    (ht : DependsOn Y (box (Count.inner (exp F.t) u) : Set Site))
    (hb : prediction Y (Count.inner (exp F.t) u) ≤ B) :
    IsBoundedObservable ((translation F n i U - F.translation u i) * Y) ∧
      prediction ((translation F n i U - F.translation u i) * Y) r ≤ fluxPrice F n C K P e B := by
  rw [translation_balance h hV hs,sub_mul]
  obtain ⟨h₁,h₁'⟩ := marked_tensor h hC hc hr hK hw hU hy ht hb
  obtain ⟨h₂,h₂'⟩ := marked_change h hC hc hr hK hw hF hy ht hb
  exact ⟨h₁.sub h₂,(Selection.Observation.Estimate.Discrete.Change.predict_sub h₁ h₂ r).trans
    (add_le_add h₁' h₂')⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
