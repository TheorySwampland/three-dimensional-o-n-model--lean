module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Tested

/-! At the initial position the external label only enters through
its wave norm. Apply the inner-wall estimate to the separated cluster,
then take its genuine reflection at the outer plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Stress.Fixed.Construction (boxWord prediction_wall)
open Stress.Fixed.Construction.Transfer (group_bounded)
open Stress.Fixed.Gap.Compact (ApartAt)
open Packing (sites History price weight)

variable {E : Type*} [NormedAddCommGroup E] {S : Finset E}
  {k r R p : ℕ} {X Z : Observable} {A C U L M : ℝ}
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost)
open Stress.Fixed.Gap.Infinity (product_price)
open Stress.Fixed.Shell (mirror_le_prediction_bounded)
open Detection.Mixing (borel borel_norm)
open Detection.Positive.Cross (Space)
open scoped InnerProductSpace

def WallCost (C : ℝ) : Prop :=
  ∀ q : ℕ, 2 ≤ q → Stress.Fixed.Construction.WallGate.Cost betaChi (box (4*q)) (box q) (cubeWall (4*q)) C

structure Front (k r : ℕ) (X : Observable) where
  center : Fin (k+1) → Site
  radius : Fin (k+1) → ℕ
  read : Fin (k+1) → Observable
  first : center 0 = 0
  size : radius 0 = r
  near : read 0 = X
  finite : ∀ i, IsBoundedObservable (read i)
  localize : ∀ i, DependsOn (read i) (box (radius i) : Set Site)
  steps : ∀ i, 2 ≤ radius i
  apart : ApartAt center radius

namespace Front

variable (w : Front k r X)

def inside (R : ℕ) := ∀ i, move (w.center i) (box (4*w.radius i)) ⊆ box (R-1)

def total : Observable := boxWord w.center w.read

theorem support (h : w.inside R) : DependsOn w.total (box R : Set Site) := by
  intro σ τ he
  unfold total boxWord
  refine Finset.prod_congr rfl fun i _ => w.localize i fun x hx => he (w.center i + x) ?_
  exact Critical.Cut.box_subset (Nat.sub_le _ _) (h i ((mem_move _ x).mpr
    (Critical.Cut.box_subset (by omega) hx)))

theorem bounded : IsBoundedObservable w.total := group_bounded w.finite w.center Finset.univ

theorem initial (w : Front S.card r X) (h : WallCost C) (hc : 0 < C) (hu : 0 ≤ U)
    (hx : prediction X r ≤ U) (hw : Prices S M (fun i : Fin S.card =>
      prediction (w.read i.succ) (w.radius i.succ)))
    (hr : 2 ≤ R) (hi : w.inside R) (hp : 8*R < p)
    (z : Space) (hz : ‖z‖ ≤ L) :
    |⟪borel p w.total,z⟫_ℝ| ≤ (price S * (C*M)^S.card) * (C^2*U*L) := by
  have he := product_price w.apart (fun i => by have := w.steps i; omega)
    (show 0 < R by omega) hi hc (fun i => h _ (w.steps i)) w.finite w.localize
  have hn (i) := prediction_nonneg (w.finite i) (w.radius i)
  rw [Fin.prod_univ_succ,w.near,w.size] at he
  have hb : ‖borel p w.total‖ ≤ C * (C^(S.card+1) * (U * (M^S.card*price S))) := by
    rw [borel_norm w.bounded (w.support hi) (by omega)]
    refine (mirror_le_prediction_bounded NonGaussian.Threshold.free_at_chi
      (by omega) hc (h R hr) w.bounded (w.support hi) hp).trans ?_
    exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hx (hw.product (fun i => hn i.succ))
        (Finset.prod_nonneg (fun i _ => hn i.succ)) hu) (pow_nonneg hc.le _))) hc.le
  refine (abs_real_inner_le_norm ..).trans ((mul_le_mul hb hz (norm_nonneg _)
    ((norm_nonneg _).trans hb)).trans_eq ?_)
  rw [pow_succ,mul_pow]
  ring

end Front

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion
