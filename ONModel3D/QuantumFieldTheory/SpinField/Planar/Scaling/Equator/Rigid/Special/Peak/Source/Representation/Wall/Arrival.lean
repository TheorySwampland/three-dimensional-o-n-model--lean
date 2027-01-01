module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Wall.Billing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! After fixing a genuine observation annulus, all room and sensor-size requirements hold together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall

open MeasureTheory Real Set Stress.Fixed NonGaussian
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Price (Paid)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Selection.Observation.Estimate.Single (spin)

open Filter Metric
open Expansion (Schedule)
open Equator.Quiet.Profile.Transport
open Optics (window Whole)
open scoped Topology

variable {u : Ultrafilter ℕ} {F : ℕ → Frame} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {a x l q : ℕ → ℝ} {B C c : ℝ} {φ : ℝ → ℝ}
    (h : Cloud.Route u F ν a q x l C φ)

private theorem mk_mesh {G : Frame} (he : G.ν = ν) (S : Schedule ν B) {n m : ℕ} {b : ℝ}
    (hi : Cloud.Prepared S.P G b) (hs : G.ρ ≤ c/2) (h₁ : m ≤ Gradient.radius G)
    (h₀ : 2*S.P.U*G.ρ ≤ b) (hk : b ≤ μ S.T*(c/2)) (hl : 128 ≤ μ S.T*(c/2)*exp G.t)
    (h₂ : n ≤ ⌈8*(δ*(c/2))*exp G.t⌉₊) (ho : G.ρ ≤ (μ S.T*(c/2))^3) :
    Mesh G (he.symm ▸ S) n m b c := by
  subst ν
  exact ⟨⟨hi.time,hi.smooth,hi.fine,hi.room,hi.small⟩,hs,h₁,h₀,hk,hl,h₂,ho⟩

include h

theorem arrive (S : Schedule ν B) (n m : ℕ) (hc : 0 < c) :
    ∀ᶠ i in u, Mesh (F i) ((h.setup.state i).symm ▸ S) n m (l i) c := by
  have hu := S.P.spin.size
  have hm := mul_pos (μ_mem S.T).1 (half_pos hc)
  have hd := mul_pos (mul_pos (by norm_num : (0:ℝ) < 8) δ_mem.1) (half_pos hc)
  rw [mul_assoc] at hd
  have ht := tendsto_exp_atTop.comp h.setup.top
  have hl := h.hole.const_mul (2*S.P.U)
  rw [mul_zero] at hl
  filter_upwards [h.prepared S.P,h.setup.limit.eventually_le_const (half_pos hc),
    h.fine.eventually (eventually_ge_atTop (m:ℝ)),h.slice,hl.eventually_le_const one_pos,
    h.hole.eventually_le_const hm,(ht.const_mul_atTop hm).eventually_ge_atTop 128,
    (ht.const_mul_atTop hd).eventually_ge_atTop (n:ℝ),
    h.setup.limit.eventually_le_const (pow_pos hm 3)] with i hi hs hr hx hj hk hl hn ho
  have h₀ : 2*S.P.U*(F i).ρ ≤ l i := by
    have hp := (exp_pos _).trans_le hx.scale
    refine (mul_le_mul_of_nonneg_left hx.small (by linarith only [hu] : 0 ≤ 2*S.P.U)).trans ?_
    rw [sq,← mul_assoc]
    exact mul_le_of_le_one_left hp.le hj
  have h₁ : m ≤ Gradient.radius (F i) := by
    apply (Nat.cast_le (α := ℝ)).mp
    refine le_trans ?_ (Nat.le_ceil _)
    linarith only [hr,Nat.cast_nonneg (α := ℝ) m]
  have h₂ : n ≤ ⌈8*(δ*(c/2))*exp (F i).t⌉₊ :=
    (Nat.cast_le (α := ℝ)).mp (hn.trans (Nat.le_ceil _))
  exact mk_mesh (h.setup.state i) S hi hs h₁ h₀ hk hl h₂ ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall
end
