module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Drive.Segment
import Mathlib.Tactic.Positivity

/-! The logarithmic derivative of the physical response
converges at every separated pair. Its normalization is the
amplitude at the original visit, with no shift of time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Drive

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Equator.Quiet.Profile (codim)
open Critical NonGaussian
open Source.Insertion (driveTest)
open Expansion (affine Along Sites)
open Optics (intensity)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C B H d : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame} {a l x r W v w : ℕ → ℝ} {φ : ℝ → ℝ}
    {ω b : ℕ → Point 2 → ℝ} {L D : Point 2 → ℝ} {z : ℕ → Site} {y : Point 2}

theorem whole {f : ℕ → Point 2 → ℝ}
    (hB : 0 < B) (hl : Continuous L) (ht : Cloud.tracks u f (intensity d L))
    (hf : ∀ᶠ i in u, ∀ z, f i z ≤ B*Decay.density z) :
    Optics.Whole (intensity d L) := by
  have hc : Continuous (intensity d L) := (continuous_const.mul hl).rexp
  refine ⟨B,hB,⟨one_pos,le_rfl⟩,hB,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,hc.measurable,fun z => ?_⟩
  rw [abs_of_pos (by exact exp_pos _ : 0 < intensity d L z)]
  exact le_of_tendsto (ht z (fun _ => z) tendsto_const_nhds) (hf.mono fun _ hi => hi z)

theorem limit (h : Cloud.Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2)
    (hs : Sites u F l v w z ω y L) (hd : Scaled u F d)
    (hA : ∀ᶠ i in u, IsBoundedObservable (F i).A)
    (hw : Tendsto W u atTop) (hl : Germ u ω L) (hb : Germ u b D)
    (hcont : ∀ᶠ i in u, Continuous (ω i) ∧ Continuous (b i))
    (hH : 0 < H) (ht : ∀ᶠ i in u, ∀ z, |b i z| ≤ H)
    (hB : 0 < B) (hf : ∀ᶠ i in u, ∀ z, actual F W ω i z ≤ B*Decay.density z)
    (hL : ContDiff ℝ 1 L) (hD : ContDiff ℝ 1 D) (hH' : ∀ z, |D z| ≤ H) :
    Tendsto (fun i => (F i).response (v i) (w i) (z i) (cut (W i)) (ω i) (b i)/a i^2)
      u (𝓝 (deriv (fun t : ℝ => Optics.result A φ d (L+t • D) 0 y) 0)) := by
  obtain ⟨κ,hκ,he⟩ := along h hs hd hw hl hb hcont hH ht hB hf
  have ha := whole hB hL.continuous he.start hf
  rw [(Surface.derivative h A hρ ha hL hs.away hD hH').deriv]
  have hp : Tangent.Base u F z (2*B) (actual F W ω) (intensity d L) :=
    ⟨by simpa only [affine,zero_smul,add_zero] using he.applied (t := 0) (by simp),
      he.start,he.zero,he.endpoint⟩
  have ho : Tangent.Trace u F z b y D :=
    ⟨hb.tracks _ (fun _ => 0) tendsto_const_nhds,hb.tracks _ _ hs.center⟩
  have h₁ := Tangent.effect_limit h A hs hκ he
  have h₂ := Tangent.derivative h A hs hp ho
  refine (h₁.add h₂).congr' ?_
  filter_upwards [hA,h.setup.smooth,hw.eventually (eventually_gt_atTop 0),hcont]
    with i hi hj hk hm
  exact (identity (hd.free i) hj hi hk hm.1 hm.2).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Drive
end
