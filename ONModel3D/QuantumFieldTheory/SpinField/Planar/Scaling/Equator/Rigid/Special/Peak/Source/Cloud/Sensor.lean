module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Magnetic
import Mathlib.Tactic.Linarith

/-! Pay for the smoothed point and replace it by the bare
lattice point in a second, smaller puncture after taking the
lattice limit. The pricing table stays fixed throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open scoped Topology
open Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame Pricing PositiveSource)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Critical

variable {F : ℕ → Frame} {u : Ultrafilter ℕ} {X : ℕ → Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {d R B : ℝ} {g : ℕ → Point 2 → ℝ}

theorem Background.positive {f : Point 2 → ℝ} (h : Background R B f) : PositiveSource f B :=
  ⟨h.1.compact, fun y => ⟨h.2 y, (le_abs_self _).trans (h.1.bound y)⟩⟩

structure Prepared (P : Pricing ν B) (G : Frame) (d : ℝ) : Prop where
  state : G.ν = ν
  time : 0 ≤ G.t
  smooth : 0 < G.ρ
  fine : (P.size : ℝ) ≤ G.ρ * exp G.t
  room : P.U * G.ρ ≤ d
  small : 8*d ≤ 1

theorem Prepared.point {G : Frame} {P : Pricing ν B} (h : Prepared P G d)
    {f : Point 2 → ℝ} (hf : PositiveSource f B) (z : Site) :
    Paid (G.region z d) (G.site f) (G.point (G.position z)) (P.magnetic*d^(-(3/4:ℝ))) ∧
    Paid (G.region z d) (G.site f) (G.point (G.position z) - G.mask d z f (shift z G.bare))
      (P.magnetic*(d^(3/2:ℝ) + G.ρ/d*d^(-(3/4:ℝ)))) := by
  have he := h.state
  subst ν
  have hr : G.Ready P d := ⟨h.time,h.smooth,h.fine,h.room,h.small⟩
  exact ⟨hr.paid_magnetic hf z, hr.paid_bare hf z⟩

def Fine (u : Ultrafilter ℕ) (F : ℕ → Frame) :=
  Tendsto (fun i => (F i).ρ * exp (F i).t) u atTop

theorem Setup.prepare (h : Setup u F ν X) (hf : Fine u F) (P : Pricing ν B)
    (hd : 0 < d) (h₈ : 8*d ≤ 1) : ∀ᶠ i in u, Prepared P (F i) d := by
  have ht := h.limit.const_mul P.U
  rw [mul_zero] at ht
  filter_upwards [h.top.eventually (eventually_ge_atTop 0), h.smooth,
    hf.eventually (eventually_ge_atTop (P.size:ℝ)), ht.eventually_lt_const hd] with i hi hi' hj hk
  exact ⟨h.state i,hi,hi',hj,hk.le,h₈⟩

theorem Setup.sensor (h : Setup u F ν X) (hf : Fine u F) (P : Pricing ν B)
    (he : ∀ᶠ i in u, PositiveSource (g i) B)
    (hd : 0 < d) (h₈ : 8*d ≤ 1) (z : ℕ → Site) : Sensor u F g z d := by
  refine ⟨⟨_, mul_pos P.magnetic_pos (rpow_pos_of_pos hd (-(3/4:ℝ))), ?_⟩, fun ε hε => ?_⟩
  · filter_upwards [h.prepare hf P hd h₈,he] with i hi hi'
    exact (hi.point hi' (z i)).1
  have ht := (tendsto_exp_neg_atTop_nhds_zero.rpow_const
    (.inr (show (0:ℝ) ≤ 3/2 by norm_num))).const_mul P.magnetic
  rw [Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0), mul_zero] at ht
  filter_upwards [ht.eventually_lt_const hε,
    tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hd] with s hs hs'
  let b := exp (-s)
  have hb : b ≤ d := hs'.le
  have hu := (((h.limit.div_const b).mul_const (b^(-(3/4:ℝ)))).const_add
    (b^(3/2:ℝ))).const_mul P.magnetic
  rw [zero_div,zero_mul,add_zero] at hu
  filter_upwards [h.prepare hf P (exp_pos (-s)) (by change 8*b ≤ 1; linarith),
    hu.eventually_lt_const hs,he] with i hi hj hk
  exact (((hi.point hk (z i)).2.extend ((F i).region_mono _ hb)).mono hj.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
