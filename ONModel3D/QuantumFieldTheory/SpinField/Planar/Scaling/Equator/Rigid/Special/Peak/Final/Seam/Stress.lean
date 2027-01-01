module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Mesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Carry tracelessness, scalar symmetry and the cubic prediction gain to every admissible absolute aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open Selection.Observation.Estimate.Discrete (Raw tensor vector vector_sub)
open WallFilter (grad_sub)
open WallFilter.Lattice (pair_sub)
open Equator.Quiet.Profile.Insertion (Entries Edge)
variable {U V : Raw} {M K H : ℝ}

open Peak.Wall (terminal)
open Selection.Observation.Estimate.Discrete.Change.Coarse (trajectory)
open Stress.Fixed.Construction.Mesh
open WallFilter.Linear
open scoped Topology
variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

structure StressData (U : ℝ → Raw) (t d : ℝ) : Prop where
  trace : ∀ σ, (U t σ).trace = 0
  scalar : ∀ i j, IsScalarProbe (fun σ => U t σ i j)
  next_trace : ∀ σ, (U (t+1) σ).trace = 0
  next_scalar : ∀ i j, IsScalarProbe (fun σ => U (t+1) σ i j)
  bound : ∀ u : ℝ, 0 < u → |log u| ≤ d/64 →
    WallFilter.Linear.Entries (Count.inner (exp (t+1)) u) (U t-U (t+1)) (2 * exp (-d))

set_option maxHeartbeats 900000 in
theorem stress_data (s : Scene hν hS hp) :
    ∀ᶠ t : ℝ in atTop, ∀ d ∈ Icc (4096:ℝ) (t^s.R.ξ), StressData s.R.V t d := by
  have ha := s.R.reading.table
  obtain ⟨_,_,hl⟩ := Equator.Quiet.Profile.Insertion.located hν s.R.hk s.R.params
    (zero_lt_one.trans s.R.fast).le ha.power ha.unit ha.room s.R.window
  have ht : Tendsto (fun t : ℝ => t+1) atTop atTop := tendsto_atTop_mono (fun t => le_add_of_nonneg_right one_pos.le) tendsto_id
  have he : ∀ᶠ t : ℝ in atTop, Selection.Speed.error s.R.ξ t ≤ 1/64 :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_rpow_atTop ha.power)).eventually_le_const
      (by norm_num : (0:ℝ)<1/64)
  filter_upwards [differences s,ht.eventually (differences s),hl,ht.eventually hl,he,
    ht.eventually he,eventually_ge_atTop (0:ℝ)] with t h₁ h₂ h₃ h₄ h₅ h₆ h₇ d hd
  have hv := h₃ 1 ⟨one_pos,le_rfl⟩ h₅
  have hw := h₄ 1 ⟨one_pos,le_rfl⟩ h₆
  refine ⟨hv.trace,hv.scalar,hw.trace,hw.scalar,fun u hu hh => ?_⟩
  obtain ⟨_,hx,hy⟩ := inside_le t hd.1 hu hh
  have hm := hd.2.trans (rpow_le_rpow h₇ (le_add_of_nonneg_right zero_le_one) ha.power.le)
  have hk := common_entries (h₁ _ (hx.trans (by linarith only [hd.2])))
    (h₂ _ (hy.trans (by linarith only [hm])))
  rw [common_wall _ hu]
  refine ⟨hk.bounded,hk.support,fun i j => (hk.price i j).trans ?_⟩
  rw [two_mul]
  exact add_le_add (exp_le_exp.mpr (neg_le_neg hm)) (exp_le_exp.mpr (neg_le_neg hd.2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
