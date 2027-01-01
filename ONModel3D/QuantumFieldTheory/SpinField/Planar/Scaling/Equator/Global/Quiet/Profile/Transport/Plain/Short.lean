module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Integral.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Short.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Bulk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Move the unmarked insertion to a larger hole at fixed outer radius.
The estimate is uniform in the optical parameter and the lattice site. -/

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

open Insertion (Pricing Edge Rate)
variable {P : Pricing F.ν B} {τ : Rate F.ν}
    {C J N p R q l μ η σ t m : ℝ}

structure Corridor (F : Frame) {B : ℝ} (P : Pricing F.ν B) (τ : Rate F.ν)
    (C J K t p σ u : ℝ) : Prop where
  ready : F.Ready P u
  chain : F.Chain τ C J p t u 1
  holder : σ ∈ Ioc 0 τ.E.α
  small : σ ≤ 1
  slow : p ≤ σ/2
  time : 0 ≤ t
  signal : exp (-(t/8)) ≤ u
  smooth : F.ρ ≤ u^2
  edge : Edge K
  positive : 0 < K

def shortCost (P : Pricing ν B) (τ : Rate ν) (C J K t p σ D q : ℝ) :=
  Insertion.Short.fee P τ C K D σ * Insertion.Short.residual τ J p t (1/8) * (q/(1/8))^(σ/2)

theorem Regular.holder (h : Regular B D M f ω) (hd : 0 ≤ D) (hs : σ ≤ 1)
    {y : Point 2} (he : dist x y ≤ 1) :
    |f x-f y| ≤ D * dist x y ^ σ := by
  refine (h.slope x y).trans (mul_le_mul_of_nonneg_left ?_ hd)
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hz|hz
  · rw [← hz]; exact rpow_nonneg (by norm_num) _
  exact (rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_ge hz he hs)

theorem Corridor.shorten (h : Corridor F P τ C J K t p σ u)
    (hf : Regular B D M f ω) (hd : 0 ≤ D) (hq : u ≤ q) (hh : τ.margin*q ≤ 1/8) (hm : 34*q ≤ 1) (z : Site) :
    |F.one u z f ω-F.one q z f ω| ≤ shortCost P τ C J K t p σ D q := by
  have hq' : q ≤ 1 := by linarith only [hm]
  have hc : F.Chain τ C J p t u q := fun b hb =>
    h.chain b ⟨hb.1,hb.2.trans hq'⟩
  have he := hc.shorten h.ready hq hh (by norm_num) h.holder h.slow h.time h.signal
    h.smooth h.edge h.positive hf.source hd
    (fun _ hy => hf.holder hd h.small (hy.trans hm)) (Frame.Clear.one F _ z) ω
  rw [mul_one,mul_one,mul_one] at he
  exact he

theorem absent (hf : Regular B D M f ω) (hu : 0 < u) (hs : 4*u ≤ 1)
    (hz : D+1 ≤ ‖F.position z‖) :
    F.insert u z f ω = translateMark z F.A := by
  have he : F.removed u z f = 0 := by
    funext x
    by_cases hx : f x = 0
    · rw [Frame.removed,hx,zero_mul,Pi.zero_apply]
    have hm : ‖x‖ < D := lt_of_not_ge fun hh => hx (hf.support _ hh)
    have hv : 4*u ≤ ‖x-F.position z‖ := by
      linarith only [norm_le_norm_add_norm_sub x (F.position z),hs,hz,hm]
    rw [Frame.removed,cut_zero hu hv,mul_zero,Pi.zero_apply]
  have ht := hf.support (F.position z) (by linarith only [hz])
  funext s
  simp [Frame.insert,ht,he,Frame.field]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
