module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Connected
import Mathlib.Tactic.Linarith

/-! The two holes can close at different rates, even along
the lattice sequence. Obtain a single shared separating wall
from the nonzero limiting separation, then shrink the cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay

open Filter MeasureTheory Real Set Cloud
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource pricing)
open Critical Stress.Fixed
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {C B L N d : ℝ} {a r x l b c : ℕ → ℝ} {φ : ℝ → ℝ}
    {z : ℕ → Site} {g w : ℕ → Point 2 → ℝ}
    {f ω : Point 2 → ℝ} {y : Point 2}

theorem endpoints (h : Route u F ν a r x l C φ)
    (he : ∀ᶠ i in u, Applied B (g i)) (hg : tracks u g f)
    (hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 y)) (hy : y ≠ 0)
    (h₀ : Tendsto (fun i => w i 0) u (𝓝 (ω 0)))
    (h₁ : Tendsto (fun i => w i ((F i).position (z i))) u (𝓝 (ω y)))
    (hx : Varies u g 0) (hy' : Varies u g (fun i => (F i).position (z i)))
    (hb : ∀ᶠ i in u, l i ≤ b i) (hb' : Tendsto b u (𝓝 0))
    (hc : ∀ᶠ i in u, l i ≤ c i) (hc' : Tendsto c u (𝓝 0)) :
    ∃ d > (0:ℝ), ∃ N L : ℝ, (∀ᶠ i in u, (F i).Pairing (g i) (z i) d d N) ∧
      Cloud.Endpoint u F a b 0 g w φ (f 0) (ω 0) d L ∧ Cloud.Endpoint u F a c z g w φ (f y) (ω y) d L := by
  have hf : ∀ᶠ i in u, PositiveSource (g i) B :=
    he.mono fun _ hi => hi.compact.choose_spec.positive
  obtain ⟨P⟩ := pricing h.setup.free he.exists.choose_spec.1.1.positive.le
  obtain ⟨T⟩ := Equator.Quiet.Profile.Insertion.rate h.setup.free
  have hp : (fun i => (F i).position ((0 : ℕ → Site) i)) = 0 := by
    funext i
    exact Frame.position_zero _
  have hu₀ := h.endpoint P T (p := 0) (w := w) (t := ω 0) (s := f 0) hf
    (hg _ _ (by rw [hp]; exact tendsto_const_nhds))
    (by simpa only [Pi.zero_apply,Frame.position_zero] using h₀) (by rw [hp]; exact hx) hb hb'
  have hu₁ := h.endpoint P T hf (hg _ _ hz) h₁ hy' hc hc'
  obtain ⟨j,⟨Q,hj⟩,⟨M,hM⟩,N,hN⟩ := ((h.separation T hf hz hy).and (hu₀.and hu₁)).exists
  exact ⟨_,mul_pos ((by norm_num : (0:ℝ) < 2).trans_le T.margin_ge) (exp_pos (-j)),Q,max M N,
    hj,hM.mono (le_max_left M N),hN.mono (le_max_right M N)⟩

open Equator.Quiet.Profile.Insertion (cut)
open Mixed (Symbol Table)

theorem joint_eq {t : ℕ → ℝ} {X : ℕ → Observable} (A : Table u ν t X)
    (f : Point 2 → ℝ) (k l : Symbol) (x y : Point 2) (r s : ℝ) :
    jointValue A f k l x y (cut r) (cut s) = connected A f k l x y r s := by
  have h₁ (x : Point 2) (r : ℝ) : perforate ![x] ![cut r] f = puncture ![x] ![r] f := by
    funext z
    simp [perforate,puncture]
  have h₂ : perforate ![x,y] ![cut r,cut s] f = puncture ![x,y] ![r,s] f := by
    funext z
    simp [perforate,puncture,Fin.prod_univ_two]
  rw [jointValue,connected,one,one,two,single,single,double,h₁,h₁,h₂]

theorem standard_eq {t : ℕ → ℝ} {X : ℕ → Observable} (A : Table u ν t X)
    (f : Point 2 → ℝ) (x y : Point 2) (r s c d : ℝ) :
    pair A f x y (standard r s c) (standard r s d) = combined A f x y r s c d := by
  simp only [pair,standard,joint_eq,combined]

theorem corrected_eq (G : Frame) (X : Observable) (f : Point 2 → ℝ) (p : Site)
    (r s c : ℝ) :
    corrected G X f p (standard r s c) = Cloud.corrected G X f p r s c := rfl

theorem convergence (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (h : Setup u F ν (Reference.reading F a)) (he : ∀ᶠ i in u, Applied B (g i))
    (hg : tracks u g f) (hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 y))
    (hy : y ≠ 0) (hp : ∀ᶠ i in u, (F i).Pairing (g i) (z i) d d N)
    (hx : Cloud.Endpoint u F a b 0 g w φ (f 0) (ω 0) d L)
    (hy' : Cloud.Endpoint u F a c z g w φ (f y) (ω y) d L) :
    Tendsto (fun i => (F i).pair (b i) (c i) (z i) (g i) (w i) / a i^2)
        u (𝓝 (compactPair A φ f ω 0 y)) ∧
      Tendsto (fixedPair A φ f ω 0 y) shrinking (𝓝 (compactPair A φ f ω 0 y)) := by
  refine endpoint_limit (P := fixedPair A φ f ω 0 y) hp hx hy' ?_
  have h₀ : Tendsto (fun i => (F i).position 0) u (𝓝 0) := by simp [Frame.position_zero]
  have hl := tendsto_exp_neg_atTop_nhds_zero.const_mul 16
  rw [mul_zero] at hl
  rw [shrinking, eventually_curry_iff]
  filter_upwards [hl.eventually_lt_const (dist_pos.mpr hy.symm)] with r hr
  filter_upwards [eventually_ge_atTop r] with s hs
  have hv (c : ℝ) := standard_fits (c := c) (exp_pos (-r)) (exp_pos (-s))
    (exp_le_exp.mpr (neg_le_neg hs))
  have h₁ := pair_limit A h he hg (hv (coefficientValue φ r (f 0) (ω 0)))
    (hv (coefficientValue φ r (f y) (ω y))) (p := fun _ => 0) h₀ hz (by linarith only [hr])
  simp only [corrected_eq,standard_eq] at h₁
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay
end
