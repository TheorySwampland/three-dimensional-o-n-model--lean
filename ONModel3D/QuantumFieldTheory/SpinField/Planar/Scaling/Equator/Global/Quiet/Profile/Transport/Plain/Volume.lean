module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Plain.Short
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The difference of two unmarked equations is supported in the physical
source neighbourhood. Consequently shortening pays no outer volume loss. -/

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

theorem compact_volume (h : 1 ≤ D*exp F.t) {Y : Site → ℝ} (hk : 0 ≤ K)
    (hy : ∀ z, |Y z| ≤ ((exp F.t)^3)⁻¹*K) (hz : ∀ z, D ≤ ‖F.position z‖ → Y z = 0)
    (hr : D ≤ R) :
    |∑ z ∈ box (F.extent R), Y z| ≤ 27*9^3*D^3*K := by
  have he : F.extent D ≤ F.extent R := Nat.ceil_mono (by gcongr)
  rw [← Finset.sum_subset (Critical.Cut.box_subset he) (f := Y) ?_]
  · refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun z _ => hy z).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Frame.extent_volume h) hk
  intro z _ hx
  refine hz z ?_
  rw [mem_box_norm,not_le] at hx
  rw [Frame.position_norm,le_div_iff₀ (exp_pos _)]
  unfold Frame.extent at hx
  linarith only [h,hx,Nat.le_ceil (8*(D*exp F.t))]

def switchCost (P : Pricing ν B) (τ : Rate ν) (C J K t p σ D q : ℝ) :=
  27*9^3*(D+1)^3*shortCost P τ C J K t p σ D q

theorem Corridor.total (h : Corridor F P τ C J K t p σ u)
    (hf : Regular B D M f ω) (hd : 0 ≤ D) (hq : u ≤ q) (hh : τ.margin*q ≤ 1/8)
    (hm : 34*q ≤ 1) (hr : D+1 ≤ R) :
    |Ward.total F u R f ω - Ward.total F q R f ω| ≤ switchCost P τ C J K t p σ D q := by
  have hu := h.ready.positive
  have hv := hu.trans_le hq
  have hl : 1 ≤ (D+1)*exp F.t :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hd]) (one_le_exp h.ready.time)
  have hk := (abs_nonneg _).trans (h.shorten hf hd hq hh hm 0)
  have hR : 0 < R := by linarith only [hd,hr]
  rw [Ward.total,Ward.total,← Finset.sum_sub_distrib]
  refine compact_volume hl hk (fun z => ?_) (fun z hz => ?_) hr
  · have he := (F.clip_cut hR).bound z
    rw [← mul_sub,abs_mul,abs_of_nonneg he.1]
    exact mul_le_mul he.2 (h.shorten hf hd hq hh hm z) (abs_nonneg _) (by positivity)
  rw [Frame.one,Frame.one,absent hf hu (by linarith only [hm,hq,hu]) hz,
    absent hf hv (by linarith only [hm,hv]) hz,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
