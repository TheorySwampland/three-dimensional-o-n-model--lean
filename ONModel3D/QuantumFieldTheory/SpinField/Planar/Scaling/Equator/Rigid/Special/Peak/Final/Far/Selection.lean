module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Sample.Visit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The doubled logarithmic radius leaves room for the rounding and the translated sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far

open Critical NonGaussian Real Filter Set Stress.Fixed
open Peak Peak.Curvature
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
variable (s : Scene hν hS hp)

open Source
open Equator.Quiet.Profile.Insertion (Rate)
open Tail.Scale (order)
open Tail.Sampling (factor)
open Source.Expansion (Schedule)

variable {r : Rates} {T : Rate ν} {δ ε γ B B₀ C D J b : ℝ} {n : ℕ}
    {S₀ : Schedule ν B}

def allowance (T : Rate ν) := min 1 (2*Tail.Sampling.factor (order T))⁻¹

theorem allowance_mem (T : Rate ν) : allowance T ∈ Ioc (0:ℝ) 1 := by
  have hp := Tail.Sampling.factor_le (Tail.Scale.order_pos T)
  have hi : 0 < Tail.Sampling.factor (order T) := by linarith only [hp]
  exact ⟨lt_min one_pos (by positivity),min_le_left ..⟩

set_option maxHeartbeats 1200000 in
theorem selection (hr : s.Room r (allowance T) 1)
    (hc : S₀.C = s.initial.g.cost) (hs : Weights S₀ n b (order T) ε J B₀ C D)
    (hγ : 0 < γ) :
    s.Deep fun z =>
      let M := s.depth z.L z.R z.j
      let F := s.frame r z.L z.R z.j
      let w := s.window r z.L z.R z.j
      ReferenceBound F M (s.size z) ε S₀.D →
        Reading F w w.L (γ*M) (s.size z) := by
  have ho := hr.outer.2.trans
    (mul_le_of_le_one_left hr.exponent.1.le (allowance_mem T).2)
  have hi := hr.inner.2.trans
    ((mul_le_of_le_one_left hr.outer.1.le (allowance_mem T).2).trans ho)
  have hl : r.b₄ ≤ 1/32 := by
    linarith only [hr.width,s.initial.g.small,ho,hr.exponent.1]
  have hp : 0 < Tail.Sampling.factor (order T) := by
    linarith only [Tail.Sampling.factor_le (Tail.Scale.order_pos T)]
  have hu : Tail.Sampling.factor (order T)*(2*r.b₄) ≤ r.b := by
    rw [← mul_assoc, mul_comm _ (2:ℝ)]
    exact (mul_le_mul_of_nonneg_left hr.outer.2 (by positivity : 0 ≤ 2*Tail.Sampling.factor (order T))).trans
      (by
        rw [← mul_assoc]
        refine mul_le_of_le_one_left hr.exponent.1.le ?_
        rw [mul_comm]
        apply (le_div_iff₀ (by positivity : (0:ℝ) < 2*Tail.Sampling.factor (order T))).mp
        rw [one_div]
        exact min_le_right ..)
  apply s.deep
  intro z hz ht hv
  apply Scene.in_ultra
  intro v hu'
  have ht' := Lattice.tail_visit (E := s.sampleTest) (T := T) hν s.R.hk s.R.params s.R.fast
    s.R.reading.table s.R.window s.initial.space s.initial.family inter_subset_right hz ht hv hu'
    hr.inner.1 hi hr.width (mul_pos two_pos hr.outer.1) hu hr.field.1 r.C
  filter_upwards [trial ht' hc hs ⟨hr.outer.1,hl⟩ hγ] with i hi
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
