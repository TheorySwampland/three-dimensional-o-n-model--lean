module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Polar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The quadratic velocity pays one extra factor of the inner
radius. The scalar costs three inverse powers, leaving two inverse
powers for the whole marked flux on its first exterior wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Entries)
open Selection.Speed (spacing)
open Selection.Observation.Estimate.Discrete (Raw tensor)
open WallFilter (Polar Scalar Reading)
open scoped Topology

open Thermal.Exclusion.Wall.Prediction (Pin)
open Equator.Quiet.Profile.Insertion (Edge)
open WallFilter.Lattice (pair)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {F : Frame} {u M P C H : ℝ} {U : Raw} {Z : Observable} {R : ℕ}

def factor (C H : ℝ) := C^2 * Count.volumeCost * (H * 5445)

theorem factor_pos (hC : 0 < C) (hH : 0 < H) : 0 < factor C H :=
  mul_pos (mul_pos (pow_pos hC _) Count.volumeCost_pos) (by positivity)

def row (F : Frame) (U : Raw) (u : ℝ) (k j i : Fin 3) :=
  pair (F.extent u+1) (Count.commutator (spacing F.t) i (F.clip u) (speed F k j))
    (Count.corrected (spacing F.t) U F.A i j)

theorem row_bound (hC : 0 < C) (hc : Pin C) (hH : 0 < H) (he : Edge H)
    (hu : 0 < u) (hR : 128 ≤ u * exp F.t) (hr : 4096 * Count.inner (exp F.t) u ≤ R)
    (E : Entries (exp F.t) u P (Count.corrected (spacing F.t) U F.A))
    (hZ : IsBoundedObservable Z) (hs : DependsOn Z (box (Count.inner (exp F.t) u) : Set Site))
    (hp : u^3 * prediction Z (Count.inner (exp F.t) u) ≤ M) (k j i : Fin 3) :
    prediction (row F U u k j i * Z) R ≤ factor C H * P * M / u^2 := by
  let X := Count.corrected (spacing F.t) U F.A i j
  let w := Count.commutator (spacing F.t) i (F.clip u) (speed F k j)
  let r := Count.inner (exp F.t) u
  have ha : Count.charge r w X ≤ Count.volumeCost * (H * (5445 * u)) * P := by
    refine (Count.charge_le (exp_pos F.t) hR (by positivity : 0 ≤ H * (5445 * u))
      (f := w) (fun _ hz => F.surface_bound he hH hu hR i
        (fun _ hy => speed_bound F hu hy k j) hz) X).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (E.price i j)
      (mul_nonneg Count.volumeCost_pos.le (by positivity)))
    unfold X
    ring
  rw [row, F.surface_pair hu hR]
  refine (layer_price hC hc (Count.inner_bounds hR).1 hr (E.scalar i j).bounded hZ
    (E.support i j) hs w).trans ?_
  have hP : 0 ≤ P := (mul_nonneg (pow_nonneg hu.le _) (prediction_nonneg ..)).trans (E.price i j)
  have hV := mul_le_mul_of_nonneg_left ha (sq_nonneg C)
  refine (mul_le_mul hV ((le_div_iff₀' (pow_pos hu 3)).mpr hp)
    (prediction_nonneg ..) (by have := Count.volumeCost_pos; positivity)).trans_eq ?_
  unfold factor
  field_simp

theorem row_scalar (E : Entries (exp F.t) u P (Count.corrected (spacing F.t) U F.A))
    (k j i : Fin 3) : IsScalarProbe (row F U u k j i) :=
  Count.pair_scalar (E.scalar i j) _ _

theorem marked_sum (F : Frame) (U : Raw) (u : ℝ) (Z : Observable) (k : Fin 3) :
    marked F U u Z k = ∑ j, ∑ i, row F U u k j i * Z := by
  simp only [marked, field, Count.traction, row, Finset.sum_mul]

theorem marked_price (hC : 0 < C) (hc : Pin C) (hH : 0 < H) (he : Edge H)
    (hu : 0 < u) (hR : 128 ≤ u * exp F.t) (hr : 4096 * Count.inner (exp F.t) u ≤ R)
    (E : Entries (exp F.t) u P (Count.corrected (spacing F.t) U F.A))
    (hZ : IsBoundedObservable Z) (hs : DependsOn Z (box (Count.inner (exp F.t) u) : Set Site))
    (hp : u^3 * prediction Z (Count.inner (exp F.t) u) ≤ M) (k : Fin 3) :
    prediction (marked F U u Z k) R ≤ 9 * (factor C H * P * M / u^2) := by
  have hb (j i) := (row_scalar E k j i).bounded.mul hZ
  rw [marked_sum]
  refine (prediction_finsetSum_le R _ (fun j => .finsetSum _ (hb j) _) _).trans ?_
  have h₁ (j) := (prediction_finsetSum_le R _ (hb j) Finset.univ).trans
    (Finset.sum_le_sum fun i _ => row_bound hC hc hH he hu hR hr E hZ hs hp k j i)
  refine (Finset.sum_le_sum (s := Finset.univ) fun j _ => h₁ j).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux
end
