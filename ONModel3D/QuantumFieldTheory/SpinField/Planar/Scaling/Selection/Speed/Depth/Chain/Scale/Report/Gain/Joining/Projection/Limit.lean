module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Climb
import Mathlib.Tactic.Positivity

/-! Exponential convergence of the actual finite-box posteriors.
The limiting vector is taken in the receiving law, with the same
uniform error for every prescribed moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

variable {X : Type} [Fintype X] {u : Marginals X} {f : ∀ n, Word X n → ℝ}
    {n N a k L₀ : ℕ} {c C d D M : ℝ}

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {hq : ∀ S y, 0 < entries q S y} {b : X → A}

def allowance (L₀ k : ℕ) (M c C d D : ℝ) :=
  2*exp (slope k c d * start L₀)*cost M C D

theorem cost_le_allowance (hM : 0 < M) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (he : 0 < slope k c d) :
    cost M C D ≤ allowance L₀ k M c C d D := by
  have hu := Real.one_le_exp (show 0 ≤ slope k c d * start L₀ by positivity)
  exact le_mul_of_one_le_left (hM.trans_le (cost_bound hM hC hD)).le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hu)

theorem reserve {n : ℕ} (hn : n ≤ start L₀) (hM : 0 < M) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (he : 0 < slope k c d) :
    cost M C D + cost M C D ≤ allowance L₀ k M c C d D * exp (-(slope k c d*n)) := by
  have hu := Real.one_le_exp (sub_nonneg.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) he.le))
  rw [sub_eq_add_neg,Real.exp_add] at hu
  have ht := (hM.trans_le (cost_bound hM hC hD)).le
  unfold allowance
  rw [← two_mul,mul_right_comm 2, mul_assoc]
  exact le_mul_of_one_le_right (by positivity) hu

theorem Tails.limit (h : Tails u f M d D L₀)
    (hM : 0 < M) (hD : 0 ≤ D) (hc : 0 < c) (hC : 0 ≤ C) (hd : 0 < d)
    (hk : 2 ≤ k) (hh : Homogeneous q) (hu : Coherent u)
    (hp : ∀ n, Image (u n) (Meet.Taylor.table q hq (box n)) (terminal b))
    (hs : ∀ {a n N : ℕ} (hn : n ≤ N), 2*a+32 ≤ n →
      Balance.Shield (u N) b a (box_subset hn) (C*exp (-(c*n)))) :
    ∃ Z, Tendsto (prediction u b hq f) atTop (𝓝 Z) ∧
      Tier.Slim hq k (slope k c d) (allowance L₀ k M c C d D) Z ∧
      ∀ n : ℕ, NormLE q k (allowance L₀ k M c C d D * exp (-(slope k c d*n)))
        (Z - prediction u b hq f n) := by
  have hk' : 0 < k := by omega
  have ha := slope_pos hk' hc hd
  have hm := cost_bound hM hC hD
  have he := hM.trans_le hm
  have hstep := fun {n N : ℕ} (hn : start L₀ ≤ n) (hN : n ≤ N) =>
    h.uniform hM hD hC hd hk hh hu hp hs hn hN
  have hz : Tendsto (fun n : ℕ => cost M C D * exp (-(slope k c d*n))) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => slope k c d * (n:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop ha
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul (cost M C D)
  have hcauchy : CauchySeq (prediction u b hq f) := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨n,hn,hs'⟩ := ((hz.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop (start L₀))).exists
    refine ⟨n,fun N hN => ?_⟩
    rw [dist_eq_norm]
    have ht := hstep hs' hN
    exact ((Meet.Reading.Orbit.Moment.two_le hk ht.1).trans ht.2).trans_lt hn
  obtain ⟨Z,hZ⟩ := cauchySeq_tendsto_of_complete hcauchy
  have htail (n : ℕ) (hn : start L₀ ≤ n) :
      NormLE q k (cost M C D * exp (-(slope k c d*n))) (Z - prediction u b hq f n) :=
    limit_moment (by positivity) (hZ.sub_const _) (eventually_atTop.mpr ⟨n,fun _ hN => hstep hn hN⟩)
  have hb (n : ℕ) : NormLE q k (cost M C D) (prediction u b hq f n) :=
    ((hp n).prediction hk' (Moment.uniform _ _ hM.le (h.bounded n))).mono hm
  have hw : NormLE q k (cost M C D) Z := limit_moment he.le hZ (.of_forall hb)
  refine ⟨Z,hZ,Passage.steps_of_approximation hq (by omega) ha hw (start L₀) ?_,fun n => ?_⟩
  · exact fun n hn => ⟨_,prediction_fixed _ _ _ _,htail n hn⟩
  rcases le_total (start L₀) n with hn|hn
  · exact (htail n hn).mono (mul_le_mul_of_nonneg_right (cost_le_allowance hM hC hD ha)
      (Real.exp_pos _).le)
  exact (hw.sub (hb n) hk').mono (reserve hn hM hC hD ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
