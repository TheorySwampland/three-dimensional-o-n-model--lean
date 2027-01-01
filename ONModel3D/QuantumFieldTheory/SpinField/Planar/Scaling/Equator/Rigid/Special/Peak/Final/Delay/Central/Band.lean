module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Well
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Sample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Inside the middle half of a visit all integer widths up to the prescribed
multiple of the source radius still belong to the same neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Strong (Placement)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {z : Peak.Sample} {r : Rates} {m : ℕ}
    {F : Frame} {w : Window} {B C R A b σ v K M : ℝ} {f : Point 2 → ℝ}

theorem long (s : Scene hν hS hp) (N : ℝ) :
    s.Late fun z => N ≤ s.depth z.L z.R z.j := by
  obtain ⟨η,hη,L,hh⟩ := s.deep (Q := fun z => N ≤ s.depth z.L z.R z.j)
    (fun _ hz ht _ => (Peak.Curvature.tendsto_atStep hz ht).eventually_ge_atTop N)
  exact ⟨L,η,hη,hh⟩

structure Band (s : Scene hν hS hp) (z : Peak.Sample) (r : Rates)
    (t : ℝ) (N : ℕ) : Prop where
  valid : s.Valid z
  depth : 8 ≤ s.depth z.L z.R z.j
  late : (N:ℝ) ≤ exp (s.depth z.L z.R z.j / 2)
  rate : r.b_f ≤ 1/4
  center : |t-z.j| ≤ s.depth z.L z.R z.j / 4

namespace Band

variable {N : ℕ} {t : ℝ}
variable (h : Band s z r t N)
include h

theorem limits :
    let M := s.depth z.L z.R z.j
    z.L+M/2 ≤ t ∧ log 4 + r.b_f*M + t ≤ z.R := by
  intro M
  have hl : M ≤ z.j-z.L := (min_le_right ..).trans (min_le_left ..)
  have hr : M ≤ z.R-z.j := (min_le_right ..).trans (min_le_right ..)
  have hv : 8 ≤ M := h.depth
  have hc := abs_le.mp h.center
  have hb := mul_le_mul_of_nonneg_right h.rate (show 0 ≤ M by linarith)
  have he : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    push_cast
    linarith only [log_le_sub_one_of_pos two_pos]
  dsimp only [M] at *
  constructor <;> linarith only [hl,hr,hv,hc.1,hc.2,hb,he]

theorem time : 0 ≤ t ∧ (N:ℝ) ≤ exp t := by
  have hi := (le_add_of_nonneg_left h.valid.2.1).trans h.limits.1
  exact ⟨le_trans (by linarith only [h.depth]) hi,h.late.trans (exp_le_exp.mpr hi)⟩

theorem interval (hR : R*A ≤ exp (r.b_f*s.depth z.L z.R z.j)) (i : ℕ)
    (hi : exp t ≤ i) (hj : (i:ℝ) ≤ 4*R*A*exp t) :
    series ν S p (log i) ∈ s.O := by
  have hp := (exp_pos _).trans_le hi
  refine h.valid.2.2 _ ⟨?_,?_⟩
  · refine le_trans ?_ ((le_log_iff_exp_le hp).mpr hi)
    linarith only [h.limits.1,h.depth]
  rw [log_le_iff_le_exp hp]
  refine hj.trans (le_trans ?_ (exp_le_exp.mpr h.limits.2))
  rw [exp_add,exp_add,exp_log (by norm_num : (0:ℝ) < 4),mul_assoc 4 R A]
  gcongr

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
