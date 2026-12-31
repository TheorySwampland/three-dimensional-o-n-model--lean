module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Convergence
import Mathlib.Tactic.Linarith

/-! The price at the common separating wall allows arbitrary
approximations at the two ends. The analytic values of such
approximations converge to the very same connected limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay

open Filter MeasureTheory Real Set Cloud
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical Stress.Fixed
open scoped Topology

abbrev Family := ℝ × ℝ → Reading

structure Approx (u : Ultrafilter ℕ) (F : ℕ → Frame) (a b : ℕ → ℝ) (p : ℕ → Site)
    (g w : ℕ → Point 2 → ℝ) (d : ℝ) (R : Family) : Prop where
  small : ∀ ε > (0:ℝ), ∀ᶠ q in shrinking, ∃ r < ε, Fits r (R q)
  close : ∀ ε > (0:ℝ), ∀ᶠ q in shrinking, Local u F g p d (fun i =>
    leg (F i) (a i) (b i) (p i) (g i) (w i) -
      corrected (F i) (Reference.scalar (F i) (a i)) (g i) (p i) (R q)) ε

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {C B L N d : ℝ} {a r x l b c : ℕ → ℝ} {φ : ℝ → ℝ}
    {z : ℕ → Site} {g w : ℕ → Point 2 → ℝ}
    {f ω : Point 2 → ℝ} {y : Point 2} {R S : Family}

theorem approx_limit (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (h : Setup u F ν (Reference.reading F a)) (he : ∀ᶠ i in u, Applied B (g i))
    (hg : tracks u g f) (hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 y))
    (hy : y ≠ 0) (hp : ∀ᶠ i in u, (F i).Pairing (g i) (z i) d d N)
    (hx : Cloud.Endpoint u F a b 0 g w φ (f 0) (ω 0) d L)
    (hy' : Cloud.Endpoint u F a c z g w φ (f y) (ω y) d L)
    (hR : Approx u F a b 0 g w d R) (hS : Approx u F a c z g w d S) :
    Tendsto (fun q => pair A f 0 y (R q) (S q)) shrinking (𝓝 (compactPair A φ f ω 0 y)) := by
  have ht := (convergence A h he hg hz hy hp hx hy').1
  have h₀ : Tendsto (fun i => (F i).position 0) u (𝓝 0) := by simp [Frame.position_zero]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hc : Continuous (fun r : ℝ => N*r*L + N*(r+L)*r) := by fun_prop
  obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    ((hc.continuousWithinAt (s := Ioi 0) (x := 0)).eventually_lt_const
      (by simpa only [mul_zero,zero_mul,add_zero] using hε))).exists
  have hd := div_pos (dist_pos.mpr hy.symm) (by norm_num : (0:ℝ) < 16)
  filter_upwards [hR.small _ hd,hS.small _ hd,hR.close r hr,hS.close r hr] with q hq hk h₁ h₂
  obtain ⟨_,hu,hU⟩ := hq
  obtain ⟨_,hv,hV⟩ := hk
  have hh := pair_limit A h he hg hU hV (p := fun _ => 0) h₀ hz (by linarith only [hu,hv])
  rw [dist_comm]
  refine (le_of_tendsto (ht.dist hh) ?_).trans_lt hr'
  filter_upwards [hp,hx.bound,hy'.bound,h₁,h₂] with i hi hxi hyi hi₁ hi₂
  rw [pair_leg]
  exact cov_error hi hxi hyi hi₁ hi₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay
end
