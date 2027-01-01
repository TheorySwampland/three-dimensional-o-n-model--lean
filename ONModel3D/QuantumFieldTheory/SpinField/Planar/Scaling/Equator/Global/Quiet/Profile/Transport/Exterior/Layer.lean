module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Exterior.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mesh.Total
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The centered estimate is used once per shifted tensor. Taking absolute
values afterwards leaves precisely the ordinary unmarked traction charge. -/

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

structure Screening (ν : State) (p C : ℝ) (k n : ℕ) : Prop where
  power : p ∈ Ioc (1:ℝ) (9/8)
  positive : 0 < C
  remote : Center.Remote ν p C k n

theorem screening (hν : IsFreeBoundaryState betaChi ν) :
    ∃ p C : ℝ, ∃ k n : ℕ, Screening ν p C k n := by
  obtain ⟨p,hp,C,hC,k,n,_,hr⟩ := Center.remote hν
  exact ⟨p,C,k,n,hp,hC,hr⟩

def loss (C p L D N : ℝ) := C*(1280*D/L)^p*N

theorem Core.wall (h : Core F f X D N) (hs : Screening F.ν p C k n)
    (hd : Distance F L D k n) (hy : Distant F (outerRadius L) Y J)
    (hz : z ∈ Count.annulus (Count.inner (exp F.t) L)) :
    |read F f X (translateMark z Y)| ≤ loss C p L D N*J := by
  have hp := zero_lt_one.trans hs.power.1
  have hk : k*centerSize F D ≤ Rigid.Special.Source.Tail.wall F (outerRadius L) := by rw [wall_eq]; exact hd.wide
  have he : 10*((Rigid.Special.Source.Tail.wall F (outerRadius L):ℝ)+Rigid.Special.Source.Tail.wall F (outerRadius L)) < ‖z‖ := by
    rw [wall_eq]
    linarith only [(Count.mem_annulus.mp hz).2]
  have hl := h.remote hs.remote hs.positive hy hd.start hk he
  rw [wall_eq] at hl
  have hJ := (prediction_nonneg ..).trans hy.price
  refine hl.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ hs.positive.le) h.positive) hJ)
  exact rpow_le_rpow (by positivity) hd.ratio hp.le

theorem Core.layer (h : Core F f X D N) (hs : Screening F.ν p C k n)
    (hd : Distance F L D k n) (ht : Outer F L J T) (he : Entries (exp F.t) u A T)
    (hu : 2*u ≤ L) (i j : Fin 3) (v : Site → ℝ) :
    Bill F f X (Count.layer (Count.inner (exp F.t) L) v (T i j))
      (loss C p L D N * Count.charge (Count.inner (exp F.t) L) v (T i j)) := by
  have hb (z : Site) : IsBoundedObservable (v z • translateMark z (T i j)) :=
    ((he.scalar i j).bounded.translate z).smul _
  refine ⟨.finsetSum _ hb _,?_⟩
  rw [Count.layer,h.toTest.sum _ hb,Count.charge,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun z hz => ?_)
  rw [read_smul,abs_mul,mul_left_comm (loss ..)]
  exact mul_le_mul_of_nonneg_left (h.wall hs hd (ht.distant he hu i j) hz) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
