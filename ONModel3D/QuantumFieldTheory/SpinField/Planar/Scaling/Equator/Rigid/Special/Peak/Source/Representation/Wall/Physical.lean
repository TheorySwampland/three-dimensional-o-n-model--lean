module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Wall.Arrival
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The same constant works before a compact annulus or an observation point has been chosen. -/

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

include h

theorem physical (T : Rate ν) {p L : Point 2 → ℝ} (hp : Whole p) (h₀ : 0 ≤ p)
    (hs : ContDiff ℝ 1 p) (hL : Continuous L) {R : ℝ} :
    ∃ K ≥ (0:ℝ), ∀ c > (0:ℝ), ∀ᶠ i in u, ∀ w,
      ‖(F i).position w‖ ∈ Icc 10000000 R → ∀ y : Point 2, ‖y‖ ∈ Icc c (span T) →
        |reading (F i) (a i) (l i) w (window p i) L y| ≤ K * ‖y‖^(-(13/4:ℝ)) := by
  obtain ⟨B,hB⟩ := hp.applied h₀
  have he := (hB 0).1.1.positive.le
  have hf (i : ℕ) : PositiveSource (window p i) B := (hB i).compact.choose_spec.positive
  obtain ⟨P⟩ := pricing h.setup.free he
  obtain ⟨D,_,hd⟩ := Expansion.unit_charge h (p := 0) (w := fun _ => L) (s := L 0)
    (by simp only [Pi.zero_apply,Frame.position_zero,tendsto_const_nhds])
  obtain ⟨H,hH,hh⟩ := holder hs
  obtain ⟨M,hm⟩ := uniform h P T hf hs hL R
  obtain ⟨E,hE,he'⟩ := edge
  obtain ⟨J,n,hj⟩ := Shield.packing ν
  obtain ⟨A,m,ha⟩ := Gradient.value h.setup.free he
  obtain ⟨D',N,hN⟩ := Shield.separation ν
  let S : Schedule ν B :=
    ⟨P,T,C,E,H,D,M,D',T.E.α,he,he',hE,hH,hN.pos.le,⟨T.E.test.gain,le_rfl⟩⟩
  refine ⟨_,quote_nonneg S A J D' M,fun c hc => ?_⟩
  have ht := (tendsto_exp_atTop.comp h.setup.top).const_mul_atTop width_pos
  filter_upwards [arrive h S n m hc,hd,hm,h.slice,ht.eventually_ge_atTop (N:ℝ),
    ht.eventually_ge_atTop 1,h.power.eventually_le_const (half_pos T.E.test.gain),
    h.power.eventually_le_const (by norm_num : (0:ℝ) < 1/4)] with i hi hi₀ hi₁ hi₂ hi₃ hi₄ hi₅ hi₆
  intro w hw y hy
  exact billing (S := S) (h.setup.state i) hi hi₂ hi₅ hi₆ hj ha hN hi₃ hi₄ (hf i) (hh i)
    hi₀ hi₁ hw hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall
end
