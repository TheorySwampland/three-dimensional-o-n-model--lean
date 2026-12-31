module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Optics.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Deformation.Approximation
import Mathlib.Tactic.Linarith

/-! Choose the common separating wall far inside the fixed
separation. Varying the mask and its logarithmic radius at
either end leaves the limit unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Optics

open Filter MeasureTheory Real Set Cloud
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource pricing)
open Critical Stress.Fixed
open Deformation (Changes Drift reading)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {C : ℝ} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {f ω : Point 2 → ℝ} {y : Point 2}
    {L R : ℝ → Decay.Mask}

theorem origin (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a)) (hd : Drift φ)
    (hf : Whole f) (hp : 0 ≤ f) (hs : ContDiff ℝ 1 f)
    (hw : Continuous ω) (hy : y ≠ 0)
    (hL : Changes L) (hR : Changes R) (s t : ℝ) :
    Tendsto (fun q => Decay.pair A f 0 y (Deformation.reading φ (f 0) (ω 0) s L q)
      (Deformation.reading φ (f y) (ω y) t R q)) shrinking (𝓝 (compactPair A φ f ω 0 y)) := by
  let z (i) := Lattice.siteAt (F i) y
  have hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 y) :=
    Lattice.position_limit (F := F) h.setup.top tendsto_const_nhds
  have h₀ : Tendsto (fun i => (F i).position ((0 : ℕ → Site) i)) u (𝓝 0) := by
    simp [Frame.position_zero]
  obtain ⟨B,hB⟩ := hf.applied hp
  have he : ∀ᶠ i in u, Decay.Applied B (window f i) := .of_forall hB
  have hv : ∀ᶠ i in u, PositiveSource (window f i) B :=
    he.mono fun _ hi => hi.compact.choose_spec.positive
  obtain ⟨P⟩ := pricing h.setup.free (hB 0).1.1.positive.le
  obtain ⟨T⟩ := Equator.Quiet.Profile.Insertion.rate h.setup.free
  have hg := window_tracks h.setup.large hs.continuous
  have hb : ∀ᶠ i in u, l i ≤ l i := .of_forall fun _ => le_rfl
  have hu₀ := h.endpoint P T (p := 0) (w := fun _ => ω) hv (hg _ _ h₀)
    ((hw.tendsto _).comp h₀) (window_varies h.setup.large hs h₀) hb h.hole
  have hu₁ := h.endpoint P T (p := z) (w := fun _ => ω) hv (hg _ _ hz)
    ((hw.tendsto _).comp hz) (window_varies h.setup.large hs hz) hb h.hole
  have ht := (tendsto_exp_neg_atTop_nhds_zero.const_mul T.margin).const_mul 8
  rw [mul_zero,mul_zero] at ht
  obtain ⟨j,hj,⟨_,hQ⟩,⟨M,hM⟩,N,hN⟩ :=
    ((ht.eventually_le_const one_pos).and ((h.separation T hv hz hy).and (hu₀.and hu₁))).exists
  have hm := mul_pos ((by norm_num : (0:ℝ) < 2).trans_le T.margin_ge) (exp_pos (-j))
  exact Decay.approx_limit A h.setup he hg hz hy hQ (hM.mono (le_max_left M N))
    (hN.mono (le_max_right M N)) (Deformation.approximation h.setup h.fine P hv hm hj hM hd hL s)
    (Deformation.approximation h.setup h.fine P hv hm hj hN hd hR t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Optics
end
