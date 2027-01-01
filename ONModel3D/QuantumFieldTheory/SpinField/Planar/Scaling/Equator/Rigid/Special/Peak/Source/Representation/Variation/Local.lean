module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Variation.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The Euclidean variation estimate is uniform on a compact annulus of distant second marks. The inner test radius has disappeared. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Variation

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource PositiveSource Rate cut cut_mem cut_zero cut_one)
open Critical NonGaussian Stress.Fixed
open Source.Insertion (cov cum)
open scoped Topology ContDiff

open Motion (SmoothTest)
open Optics (intensity window Whole)
open Surface (delta delta_zero)
variable {u : Ultrafilter ℕ} {F : ℕ → Frame} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {a x l q c : ℕ → ℝ} {C d κ : ℝ} {φ : ℝ → ℝ}
    {L D g : Point 2 → ℝ} {y : Point 2} {w : ℕ → Site}

variable (h : Cloud.Route u F ν a q x l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2)
    (hA : ∀ᶠ i in u, IsBoundedObservable (F i).A)

def Local (P : Motion.LengthPair) (L : Point 2 → ℝ) (r : ℝ) : Prop :=
  ∀ R : ℝ, ∃ K ≥ (0:ℝ), ∀ y : Point 2, ‖y‖ ∈ Icc 20000000 R →
    ∀ D, SmoothTest D → D 0 = 0 → (∀ p, D p ≠ 0 → ‖p‖ ≤ r) →
    Integrable (major D) → |slope P L D y| ≤ K * ∫ p, major D p

include h hρ hA

theorem local_bound (T : Rate ν) (hp : Whole (intensity d L)) (hl : ContDiff ℝ 1 L) :
    Local (Optics.result A φ d) L (Wall.span T) := by
  intro R
  obtain ⟨B,hB,hb⟩ := hp
  have hp' : Whole (intensity d L) := ⟨B,hB,hb⟩
  have hm (p) : |intensity d L p| ≤ B :=
    (hb.bound p).trans (mul_le_of_le_one_right hB.le (Decay.unit _))
  obtain ⟨K,hK,c,hc,hpos,he⟩ := estimates h T hp' hl (R+1)
  refine ⟨B*|d| *K,by positivity,fun y hy D hd h₀ hr hi => ?_⟩
  have hv := Lattice.position_limit (F := F) h.setup.top (tendsto_const_nhds (x := y))
  have hh (p) (hz : D p ≠ 0) := (hr p hz).trans (Wall.span_small T)
  refine le_of_tendsto (slope_limit h A hρ hp' hl hy.1 hd h₀ hh hc hpos).abs ?_
  filter_upwards [he,hA,h.slice,h.setup.smooth,hc.eventually_le_const one_pos,
    hv.norm.eventually_const_le (by linarith only [hy.1] : 10000000 < ‖y‖),
    hv.norm.eventually_le_const (by linarith only [hy.2] : ‖y‖ < R+1)]
    with i hk ha hs hρ' hu hv₁ hv₂
  exact estimate hρ' ha hl.continuous hd.1.continuous ((exp_pos _).trans_le hs.scale)
    hk.1 hu hv₁ hh hi hm hK
    (fun p h' => hk.2 _ ⟨hv₁,hv₂⟩ p (test_support hr (hpos i) h'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Variation
end
