module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Exterior.Layer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! After summing the annular traction, the quadratic velocity costs one
power of the outer radius. The centered exponent is strictly greater than one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {g : Gauge F.ν B} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

open Rigid.Special.Source.Insertion (mean_smul mean_sub mean_add Density)
open Rigid.Special.Source.Lattice (siteAt site_measurable cell_change)
variable {Z : Observable} {ι : Type} {S T : Point 2 → Observable}

open Selection.Speed (spacing)
open Construction.Displacement (step)
open QFTInfra.LatticeMaximalCorrelation renaming shift → translateMark

variable {I : Finset Site} {j : Fin 3} {w : Site} {χ : Site → ℝ}

open Rigid.Special.Source.Tail (Center Distant wall)
open Rigid.Special.WallFilter (Reading)
open Insertion (Entries Edge)
variable {p C J N : ℝ} {m k n : ℕ} {T : Count.Table}

theorem Mode.outer (h : Mode a D) (hL : 1 ≤ L) (hd : D ≤ L) (j : Fin 3)
    (z : Site) (hz : ‖z‖ ≤ 33*(L*exp F.t)) :
    |speedAt F a j z| ≤ 10890*L*L := by
  have hp : ‖F.position z‖ ≤ 33 * L := by
    rw [Frame.position_norm,div_le_iff₀ (exp_pos _),mul_assoc]
    exact hz
  exact (h.value (by linarith only [hd,hL]) (by linarith only [hL]) hp j).trans_eq (by ring)

def exteriorCost (C p L D N H J : ℝ) :=
  3*(3*(loss C p L D N * (Count.volumeCost*(H*(10890*L))*J)))

theorem Core.surface (h : Core F f X D N) (hs : Screening F.ν p C k n)
    (hd : Distance F L D k n) (ht : Outer F L J (Count.corrected (spacing F.t) U F.A))
    (he : Entries (exp F.t) u A (Count.corrected (spacing F.t) U F.A))
    (hu : 2*u ≤ L) (hL : 1 ≤ L) (hD : 1 ≤ D) (h₀ : D ≤ L)
    (hh : Edge H) (hH : 0 < H) (ha : Mode a D) :
    Bill F f X (Transport.surface F L U (speedAt F a)) (exteriorCost C p L D N H J) := by
  have hl := zero_lt_one.trans_le hL
  have hp : 0 ≤ loss C p L D N := by
    have hc := hs.positive
    have hn := h.positive
    unfold loss
    positivity
  unfold Transport.surface Count.traction exteriorCost
  refine Bill.three h.toTest fun j => Bill.three h.toTest fun i => ?_
  let v := Count.commutator (spacing F.t) i (F.clip L) (speedAt F a j)
  have hb := h.layer hs hd ht he hu i j v
  have h₁ := Count.volumeCost_pos
  have hc := Count.charge_le (f := v) (exp_pos _) hd.fine
    (show 0 ≤ H*(10890*L) by positivity)
    (fun _ hz => F.surface_bound hh hH hl hd.fine i (ha.outer hL h₀ j) hz)
    (Count.corrected (spacing F.t) U F.A i j)
  rw [Frame.surface_pair _ hl hd.fine]
  exact ⟨hb.bounded,hb.bound.trans (mul_le_mul_of_nonneg_left (hc.trans
    (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (ht.entries.price i j)
      (by positivity)))) hp)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
