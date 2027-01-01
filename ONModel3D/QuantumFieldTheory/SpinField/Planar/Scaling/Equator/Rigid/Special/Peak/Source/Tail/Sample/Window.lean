module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Scale.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Sample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The moving outer radius stays inside both the prediction range and the valid interval of comparison apertures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_one cut_zero cut_mem)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology
open Stress.Fixed
open Equator.Quiet.Profile.Insertion (cut_smooth cut_compact)
open Source.Lattice (ChartData chartDecay chartDecay_pos)
open Source.Insertion (driveTest)

open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

namespace Sampling

variable {g : Primitive.Control} {u : Ultrafilter ℕ} {F : ℕ → Frame} {w : ℕ → Lattice.Window}
    {m q a : ℕ → ℝ} {A c d B b ε J r U C D p t s l : ℝ} {n : ℕ}
    {S : Schedule ν B}


def factor (A : ℝ) := 2*(A+1)

theorem factor_le (ha : 0 < A) : 2 ≤ factor A := by unfold factor; linarith only [ha]

theorem span (hm : Tendsto m u atTop) (ha : 0 < A) (hd : 0 < d) (hc : factor A*d ≤ c)
    (hg : 16*c ≤ g.c) (hw : ∀ i, (w i).L = exp (d*m i))
    (hv : ∀ i, (w i).v = exp (-c*m i)) :
    ∀ᶠ i in u, ∀ R ∈ Icc (1:ℝ) (4*(w i).L),
      R ≤ exp (g.c*m i) ∧ (w i).v ≤ R^(-A) := by
  filter_upwards [hm.eventually_ge_atTop 0,
    (tendsto_exp_atTop.comp (hm.const_mul_atTop hd)).eventually_ge_atTop 4]
    with i hi hi' R hR
  have ht : 4 ≤ exp (d*m i) := hi'
  have he : R ≤ exp (2*d*m i) := by
    rw [show 2*d*m i = d*m i + d*m i by ring,exp_add]
    exact hR.2.trans (by rw [hw]; exact mul_le_mul_of_nonneg_right ht (exp_pos _).le)
  have h₀ : 2*d ≤ c := (mul_le_mul_of_nonneg_right (factor_le ha) hd.le).trans hc
  have h₁ : 2*d*A ≤ c := by unfold factor at hc; linarith only [hc,hd]
  refine ⟨he.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by linarith only [hg,h₀,hd]) hi)),?_⟩
  refine le_trans ?_ (rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hR.1) he (neg_nonpos.mpr ha.le))
  rw [hv,← exp_mul,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right h₁ hi]

structure Trial (u : Ultrafilter ℕ) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (F : ℕ → Frame) (w : ℕ → Lattice.Window) (a q m : ℕ → ℝ)
    (g : Primitive.Control) (A d : ℝ) : Prop where
  setup : Cloud.Setup u F ν (Reference.reading F a)
  fine : Cloud.Fine u F
  top : Tendsto m u atTop
  exponent : d ∈ Icc 0 (1/8)
  outer : ∀ i, (w i).L = exp (d*m i)
  cutoff : Tendsto (fun i => (w i).f) u atTop
  left : Tendsto (fun i => (w i).u) u (𝓝 0)
  right : Tendsto (fun i => (w i).v) u (𝓝 0)
  smooth : ∀ i, (F i).ρ = (w i).v^2
  order : ∀ᶠ i in u, (w i).v ≤ (w i).u
  small : Tendsto q u (𝓝 0)
  sign : ∀ i, 0 ≤ q i
  slice : ∀ᶠ i in u, Cloud.Slice (F i) g.cost (a i) (q i) (g.c*m i) (w i).v
  primitive : ∀ᶠ i in u, Primitive (F i).ν (F i).V (exp (F i).t) (m i) g.c
    g.cost (q i) (a i) (F i).A
  range : ∀ᶠ i in u, ∀ R ∈ Icc (1:ℝ) (4*(w i).L),
    R ≤ exp (g.c*m i) ∧ (w i).v ≤ R^(-A)


end Sampling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
