module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Outer.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the remote bounds for the exact commutator of the
corrected tensor. The common spin denominator is not expanded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real NonGaussian MeasureTheory Stress.Fixed
open QFTInfra.LatticeMaximalCorrelation (shift)
open Rigid.Special.WallFilter (Reading)
open Selection.Observation.Estimate.Discrete (Raw vector)
open Selection.Speed (spacing)

variable {F : Frame} {U : Raw} {T : Count.Table} {w : Site} {P L H D : ℝ}

def surface (F : Frame) (L : ℝ) (T : Count.Table) (i j : Fin 3) :=
  Count.layer (Count.inner (exp F.t) L)
    (Count.commutator (spacing F.t) i (F.clip L) (Count.dilation (exp F.t) j)) (T i j)

theorem flux_surface (hL : 0 < L) (hr : 128 ≤ L*exp F.t)
    (ht : ∀ σ, (U σ).trace = 0) (hV : F.V = vector (spacing F.t) U) :
    F.flux L = ∑ j, ∑ i, F.surface L (Count.corrected (spacing F.t) U F.A) i j := by
  rw [flux,defect,hV,← Count.corrected_flux (F.clip_cut hL).support ht,Count.traction]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    F.surface_pair hL hr i _ _

theorem surface_bounded (p : Entries (exp F.t) L P T) (i j : Fin 3) :
    IsBoundedObservable (F.surface L T i j) :=
  IsBoundedObservable.finsetSum _
    (fun z => ((p.scalar i j).bounded.translate z).smul _) _

theorem surface_ratio (p : Entries (exp F.t) L P T)
    (hL : 0 < L) (hr : 128 ≤ L*exp F.t)
    (hH : 0 < H) (he : Edge H) (hD : 0 ≤ D) (i j : Fin 3)
    (hq : ∀ z ∈ Count.annulus (Count.inner (exp F.t) L),
      |F.traceRatio w (shift z (T i j))| ≤
        D * prediction (T i j) (Count.inner (exp F.t) L)) :
    |F.traceRatio w (F.surface L T i j)| ≤ D*(Count.volumeCost*(H*33)*P) := by
  let m := Count.inner (exp F.t) L
  let g := Count.commutator (spacing F.t) i (F.clip L) (Count.dilation (exp F.t) j)
  have hg (z : Site) (hz : ‖z‖ ≤ 33*(L*exp F.t)) :
      |Count.dilation (exp F.t) j z| ≤ 33*L := by
    have hp : ‖F.position z‖ ≤ 33*L := by
      rw [position_norm,div_le_iff₀ (exp_pos _),mul_assoc]
      exact hz
    exact (show |F.position z j| ≤ ‖F.position z‖ by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (F.position z) j).trans hp
  have hc := Count.charge_le (f := g) (exp_pos _) hr
    (show 0 ≤ H*33 by positivity) (fun _ hz => F.surface_bound he hH hL hr i hg hz) (T i j)
  have hv := Count.volumeCost_pos
  have hh : Count.charge m g (T i j) ≤ Count.volumeCost*(H*33)*P :=
    hc.trans (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (p.price i j)
      (by positivity)))
  change |F.traceRatio w (∑ z ∈ Count.annulus m, g z • shift z (T i j))| ≤ _
  rw [traceRatio_sum (f := fun z => g z • shift z (T i j)) _ _ _
    (fun z => ((p.scalar i j).bounded.translate z).smul _)]
  refine (Finset.abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hh hD))
  rw [Count.charge,Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [traceRatio_smul,abs_mul,mul_left_comm D]
  exact mul_le_mul_of_nonneg_left (hq z hz) (abs_nonneg _)

theorem flux_ratio (hL : 0 < L) (hr : 128 ≤ L*exp F.t)
    (ht : ∀ σ, (U σ).trace = 0) (hV : F.V = vector (spacing F.t) U)
    (p : Entries (exp F.t) L P (Count.corrected (spacing F.t) U F.A))
    (hH : 0 < H) (he : Edge H) (hD : 0 ≤ D)
    (hq : ∀ i j, ∀ z ∈ Count.annulus (Count.inner (exp F.t) L),
      let T := Count.corrected (spacing F.t) U F.A
      |F.traceRatio w (shift z (T i j))| ≤
        D * prediction (T i j) (Count.inner (exp F.t) L)) :
    |F.traceRatio w (F.flux L)| ≤ 9*(D*(Count.volumeCost*(H*33)*P)) := by
  let T := Count.corrected (spacing F.t) U F.A
  have hb (j : Fin 3) : IsBoundedObservable (∑ i, F.surface L T i j) :=
    IsBoundedObservable.finsetSum _ (fun i => surface_bounded p i j) _
  rw [flux_surface hL hr ht hV,traceRatio_sum F w _ hb]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
    (g := fun _ => ∑ _ : Fin 3, D*(Count.volumeCost*(H*33)*P)) (fun j _ => ?_)).trans ?_)
  · rw [traceRatio_sum F w _ (fun i => surface_bounded p i j)]
    exact (Finset.abs_sum_le_sum_abs ..).trans
      (Finset.sum_le_sum fun i _ => surface_ratio p hL hr hH he hD i j (hq i j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
