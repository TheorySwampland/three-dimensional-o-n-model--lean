module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Sum.Insert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Identify the exact outer and inner boundary readings, with cancellation
of the lattice volume inside the two physical clip functions. -/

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

open Selection.Observation.Estimate.Discrete (diff vector tensor)
open Rigid.Special.WallFilter (grad)
open Rigid.Special.WallFilter.Lattice (pair pair_sum diff_support)
open QFTInfra.LatticeMaximalCorrelation (shift_sum shift_smul)
variable {n : ℕ} {σ : SpinConfiguration 2}

theorem boundary_outer (F : Frame) (a : Velocity) (hL : 0 < L)
    (hn : F.extent L ≤ n) (U : Raw) :
    boundary F a n (outer F L) U = surface F L U (speedAt F a) := by
  change Count.traction (spacing F.t) n (F.clip L) (speedAt F a) _ = _
  unfold Count.traction surface
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hs (z : Site) (hz : z ∉ box (F.extent L+1)) :
      Count.commutator (spacing F.t) i (F.clip L) (speedAt F a j) z = 0 := by
    have hc := (F.clip_cut hL).support
    have hp (w : Site) (hw : w ∉ box (F.extent L)) :
        F.clip L w * speedAt F a j w = 0 := by rw [hc _ hw,zero_mul]
    rw [Count.commutator,diff_support _ _ hp le_rfl z hz,
      hc _ (fun he => hz (Critical.Cut.box_subset (Nat.le_succ _) he)),zero_mul,sub_zero]
  exact (Count.extend_pair hs (Nat.add_le_add_right hn 1) _).symm

theorem boundary_sub (F : Frame) (a : Velocity) (n : ℕ) (χ ψ : Site → ℝ) (U : Raw) :
    boundary F a n (χ-ψ) U = boundary F a n χ U - boundary F a n ψ U := by
  have he (i j : Fin 3) (w : Site) :
      Count.commutator (spacing F.t) i (gateWeight F (χ-ψ)) (speedAt F a j) w =
      Count.commutator (spacing F.t) i (gateWeight F χ) (speedAt F a j) w -
      Count.commutator (spacing F.t) i (gateWeight F ψ) (speedAt F a j) w := by
    simp only [Count.commutator,diff,gateWeight,Pi.sub_apply]
    ring
  simp only [boundary,Count.traction,pair,he,sub_smul,Finset.sum_sub_distrib]

theorem speed_dilation (F : Frame) (o : Point 2) :
    speedAt F (dilation o) =
      (∑ j, o j • unitSpeed j) + Count.dilation (exp F.t) := by
  funext j w
  simp only [speedAt,dilation_value,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,unitSpeed]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [ite_eq_left rfl,mul_one]
    rfl
  intro k _ hk
  simp [Ne.symm hk]

theorem speed_special (F : Frame) (i : Fin 3) :
    speedAt F (special i) = Rigid.Special.Source.Flux.speed F i := by
  funext j w
  rw [speedAt,special_value]
  rfl

theorem boundary_inner (F : Frame) (i : Fin 3) (hr : 0 < r) (hr' : r ≤ L) (U : Raw) :
    boundary F (special i) (F.extent L) (outer F L - outer F r) U =
      Rigid.Special.Source.Flux.field F U L i - Rigid.Special.Source.Flux.field F U r i := by
  have hn : F.extent r ≤ F.extent L := Nat.ceil_mono (by gcongr)
  rw [boundary_sub,boundary_outer F _ (hr.trans_le hr') le_rfl,
    boundary_outer F _ hr hn,speed_special]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
