module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Exterior.Center
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Place the outer tensor wall at exactly the core of the large cutoff.
The inner radius also bounds the support, independently of the outer price. -/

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

def outerRadius (L : ℝ) := 100*(L/64)

theorem wall_eq (F : Frame) (L : ℝ) :
    Rigid.Special.Source.Tail.wall F (outerRadius L) = Count.inner (exp F.t) L := by
  rw [Rigid.Special.Source.Tail.wall,Count.inner,outerRadius]
  congr 1
  ring

structure Outer (F : Frame) (L J : ℝ) (T : Count.Table) : Prop where
  entries : Entries (exp F.t) L J T
  reading : ∀ i j, Reading F.ν (L/64*exp F.t) (T i j)

theorem Outer.distant (h : Outer F L J T) (ht : Entries (exp F.t) u A T)
    (hu : 2*u ≤ L) (i j : Fin 3) :
    Distant F (outerRadius L) (T i j) (prediction (T i j) (Count.inner (exp F.t) L)) := by
  refine ⟨(ht.scalar i j).orthogonal,⟨(ht.scalar i j).bounded,?_,(h.reading i j).mean_zero⟩,?_⟩
  · refine dependsOn_box_mono (Nat.floor_mono ?_) (ht.support i j)
    rw [outerRadius]
    linarith only [mul_le_mul_of_nonneg_right hu (exp_pos F.t).le]
  rw [wall_eq]

theorem center_bounds (hd : 1 ≤ D) (ht : 0 ≤ F.t) :
    exp F.t ≤ centerSize F D ∧ (centerSize F D:ℝ) ≤ 10*D*exp F.t := by
  have hp := one_le_exp ht
  have he := le_mul_of_one_le_left (exp_pos F.t).le hd
  rw [centerSize,Frame.extent,Nat.cast_add,Nat.cast_one]
  constructor
  · linarith only [he,hp,Nat.le_ceil (8*(D*exp F.t))]
  linarith only [he,hp,Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*(D*exp F.t))]

structure Distance (F : Frame) (L D : ℝ) (k n : ℕ) : Prop where
  start : n ≤ centerSize F D
  wide : k*centerSize F D ≤ Count.inner (exp F.t) L
  fine : 128 ≤ L*exp F.t
  ratio : (centerSize F D:ℝ)/Count.inner (exp F.t) L ≤ 1280*D/L

theorem distance (hd : 1 ≤ D) (ht : 0 ≤ F.t) (hn : (n:ℝ) ≤ exp F.t)
    (hk : 1280*(k:ℝ)*D ≤ L) (hl : 128 ≤ L) :
    Distance F L D k n := by
  have he := exp_pos F.t
  have hp := (by linarith only [hl] : 0 < L)
  have hm := hl.trans (le_mul_of_one_le_right hp.le (one_le_exp ht))
  obtain ⟨h₁,h₂⟩ := center_bounds hd ht
  obtain ⟨hr,_,hu⟩ := Count.inner_bounds hm
  refine ⟨Nat.cast_le.mp (hn.trans h₁),?_,hm,?_⟩
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    linarith only [hu,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_right hk he.le]
  have hr' : (0:ℝ) < Count.inner (exp F.t) L := Nat.cast_pos.mpr hr
  rw [div_le_div_iff₀ hr' hp]
  linarith only [mul_le_mul_of_nonneg_right h₂ hp.le,
    mul_le_mul_of_nonneg_right hu (zero_le_one.trans hd)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
