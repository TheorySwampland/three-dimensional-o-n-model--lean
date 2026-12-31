module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Route
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Choose a dyadic radius and a fixed tree height simultaneously.
Only the bound on the number of stages per cell, the two input
decay rates and the dimension enter this choice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Filter
open Shield.Tree (arity steps expense)
open Mesh (capacity)
open Real (exp)
open scoped Classical

structure Choice (R k m : ℕ) (α s b : ℝ) : Prop where
  large : 0 < R
  ranks : 0 < k
  depth : 0 < m
  positive : 0 < α
  path : steps grid * α ≤ exp (-1)
  small : (capacity R k 1 + 1)*price R + arity grid * α^2 ≤ α
  inner : ∀ t > (0:ℝ), Sweep.Price (2^m) (theta R) (capacity R k (2*m)) (price R)
    (gain R s) (exp (-(b*R))) (expense grid t (spacing t (R^2)) α (R^2))

variable {R k m : ℕ} {α J s b : ℝ}

theorem dyadic (hj : 0 ≤ J) (hs : 0 < s) (hs' : s ≤ 1) (b : ℝ) :
    ∃ α > (0:ℝ), ∀ᶠ t : ℕ in atTop,
      ∀ k : ℕ, 0 < k → (k:ℝ) ≤ J*((2^t:ℕ):ℝ)^3 → Choice (2^t) k (40*t) α s b := by
  obtain ⟨α,hα,ha,hp⟩ := amplitude
  refine ⟨α,hα,?_⟩
  have ht : Tendsto (fun t : ℕ => ((2^t:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide))
  filter_upwards [eventually_gt_atTop 0,ht.eventually (regular hj hs hα ha),
    ht.eventually (inner_price hj hs hs' hα ha hp b)] with t h₀ h₁ h₂
  intro k hk hh
  have he : (2:ℝ)^(40*t) = ((2^t:ℕ):ℝ)^40 := by
    rw [Nat.cast_pow,Nat.cast_two,← pow_mul,Nat.mul_comm]
  exact ⟨by positivity,hk,by positivity,hα,hp,(h₁ k _ hh he).2.1,
    fun r hr => h₂ k _ hh he r hr _ (by rw [Nat.cast_pow])⟩

theorem Choice.budget (c : Choice R k m α s b) {T : Type} [Fintype T] (G : Mesh T R k) :
    Raw.Budget G.balls grid m (capacity R k 1) (capacity R k (2*m)) (price R) α
      (theta R) (gain R s) :=
  ⟨G.density c.ranks _,c.small,(c.inner 1 zero_lt_one).rate,c.positive.le⟩

theorem Choice.big (c : Choice R k m α s b) : 1 ≤ span R k m :=
  span_large (Nat.one_le_cast.mpr c.large) c.ranks _

theorem Choice.rates (c : Choice R k m α s b) :
    0 < theta R ∧ 0 < gain R s ∧ gain R s < 1 := by
  have hR : (0:ℝ) < R := Nat.cast_pos.mpr c.large
  exact ⟨(c.inner _ zero_lt_one).positive,(c.inner _ zero_lt_one).gain,
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
