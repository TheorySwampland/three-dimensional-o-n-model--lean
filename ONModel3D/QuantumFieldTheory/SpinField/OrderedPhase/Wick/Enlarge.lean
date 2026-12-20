module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.TestMul
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A cutoff equal to one on a neighborhood of a partition tile.
Its complement removes one overlap without increasing either support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open QFTInfra.Foundation
open Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

def outerBump : ContDiffBump (0 : Point 2) := ⟨3,4,by norm_num,by norm_num⟩

def enlargeBump : RealTest := outerBump.hasCompactSupport.toSchwartzMap outerBump.contDiff

theorem hasCompactSupport_enlargeBump : HasCompactSupport (⇑enlargeBump) :=
  outerBump.hasCompactSupport

theorem enlargeBump_mem (x : Point 2) : enlargeBump x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨outerBump.nonneg,outerBump.le_one⟩

theorem enlargeBump_one {x : Point 2} (hx : ‖x‖ ≤ 3) : enlargeBump x = 1 := by
  apply outerBump.one_of_mem_closedBall
  rwa [Metric.mem_closedBall,dist_zero_right]

theorem enlargeBump_zero (x : Point 2) (hx : 4 < ‖x‖) : enlargeBump x = 0 :=
  outerBump.zero_of_le_dist (by rw [dist_zero_right]; exact hx.le)

def enlarge (ε : ℝ) (hε : 0 < ε) (k : Site) : RealTest := tile enlargeBump ε hε k

theorem enlarge_mem (ε : ℝ) (hε : 0 < ε) (k : Site) (x : Point 2) :
    enlarge ε hε k x ∈ Set.Icc (0 : ℝ) 1 := enlargeBump_mem _

variable {ε : ℝ}

theorem hasCompactSupport_enlarge (hε : 0 < ε) (k : Site) : HasCompactSupport (⇑(enlarge ε hε k)) :=
  hasCompactSupport_tile hasCompactSupport_enlargeBump hε k

theorem enlarge_one (hε : 0 < ε) (k : Site) (x : Point 2)
    (hx : ‖x - latticePoint ε k‖ ≤ 3*ε) : enlarge ε hε k x = 1 := by
  rw [enlarge,tile_apply]
  apply enlargeBump_one
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hε).le,inv_mul_eq_div]
  exact (div_le_iff₀ hε).mpr hx

theorem enlarge_zero (hε : 0 < ε) (k : Site) (x : Point 2)
    (hx : 4*ε < ‖x - latticePoint ε k‖) : enlarge ε hε k x = 0 := by
  rw [enlarge,tile_apply]
  apply enlargeBump_zero
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hε).le,inv_mul_eq_div]
  exact (lt_div_iff₀ hε).mpr hx

theorem tsupport_enlarge_subset (hε : 0 < ε) (k : Site) :
    tsupport (⇑(enlarge ε hε k)) ⊆ Metric.closedBall (latticePoint ε k) (4*ε) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact le_of_not_gt fun h => hx (enlarge_zero hε k x h)

theorem tsupport_sub_testMul (χ g : RealTest) :
    tsupport (⇑(g - testMul χ g)) ⊆ tsupport (⇑g) := by
  apply closure_mono
  intro x hx hzero
  change g x = 0 at hzero
  apply hx
  change g x - testMul χ g x = 0
  rw [testMul_apply,hzero,mul_zero,sub_zero]

theorem disjoint_tile_sub_enlarge {ψ : RealTest} (hout : ∀ x, 2 < ‖x‖ → ψ x = 0)
    (hε : 0 < ε) (k : Site) (g : RealTest) :
    Disjoint (tsupport (⇑(tile ψ ε hε k))) (tsupport (⇑(g - testMul (enlarge ε hε k) g))) := by
  have hb : tsupport (⇑(g - testMul (enlarge ε hε k) g)) ⊆
      {x | 3*ε ≤ dist x (latticePoint ε k)} := by
    refine closure_minimal ?_ (isClosed_le continuous_const (continuous_id.dist continuous_const))
    intro x hx
    change 3*ε ≤ dist x (latticePoint ε k)
    apply le_of_not_gt
    intro h
    apply hx
    change g x - testMul (enlarge ε hε k) g x = 0
    rw [testMul_apply,enlarge_one hε k x (by rw [← dist_eq_norm]; exact h.le),one_mul,sub_self]
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have hsmall := Metric.mem_closedBall.mp (tsupport_tile_subset hout hε k hx)
  have hlarge : 3*ε ≤ dist x (latticePoint ε k) := hb hy
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
