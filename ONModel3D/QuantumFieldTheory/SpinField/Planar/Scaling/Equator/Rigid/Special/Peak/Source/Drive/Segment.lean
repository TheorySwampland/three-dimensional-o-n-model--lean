module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Drive.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Reading
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the same two readings and the same source direction
both for the lattice derivative and for the optical variation.
Only an eventual positive segment is needed on the sequence. -/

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

def actual (F : ℕ → Frame) (W : ℕ → ℝ) (ω : ℕ → Point 2 → ℝ) (i : ℕ) :=
  (F i).source (cut (W i)) (ω i)

def drive (F : ℕ → Frame) (W : ℕ → ℝ) (ω b : ℕ → Point 2 → ℝ) (i : ℕ) :=
  driveTest (F i) (actual F W ω i) (ω i) (b i)

theorem along (h : Cloud.Route u F ν a r x l C φ)
    (hs : Sites u F l v w z ω y L) (hd : Scaled u F d)
    (hw : Tendsto W u atTop) (hl : Germ u ω L) (hb : Germ u b D)
    (hcont : ∀ᶠ i in u, Continuous (ω i) ∧ Continuous (b i))
    (hH : 0 < H) (ht : ∀ᶠ i in u, ∀ z, |b i z| ≤ H)
    (hB : 0 < B) (hf : ∀ᶠ i in u, ∀ z, actual F W ω i z ≤ B*Decay.density z) :
    ∃ κ > (0:ℝ), Along u F z (2*B) (actual F W ω) ((2*κ) • drive F W ω b)
      (intensity d L) ((2*κ) • Surface.delta d L D 0) := by
  obtain ⟨M,hM,hm⟩ := Lattice.codim_bound h.setup.free
  let κ := 1/(2*(M*H))
  have hk : 0 < κ := by unfold κ; positivity
  have he : 2*κ*(M*H) ≤ 1 := by unfold κ; exact le_of_eq (by field_simp)
  have hp := hd.field hw hl
  have hg := (hd.shift hw hl hb).smul (2*κ)
  have ho : Tendsto (0 : ℕ → Point 2) u (𝓝 0) := tendsto_const_nhds
  refine ⟨κ,hk,?_,hp.tracks,hg.tracks,hp.varies h.setup.large ho,hg.varies h.setup.large ho,
    hp.varies h.setup.large hs.center,hg.varies h.setup.large hs.center⟩
  filter_upwards [hw.eventually (eventually_gt_atTop 0),hcont,ht,hf] with i hi hj hh ha
  exact segment (hd.free i) hB hi hj.1 hj.2 ha hk he
    (by rw [h.setup.state]; exact hm) hh

theorem identity {G : Frame} {a v w R : ℝ} {z : Site}
    (hν : IsFreeBoundaryState betaChi G.ν) (hρ : 0 < G.ρ)
    (hA : IsBoundedObservable G.A) (hR : 0 < R) (hl : Continuous L) (hb : Continuous D) :
    G.response v w z (cut R) L D / a^2 =
      Surface.reading G a v w z (G.source (cut R) L)
        (driveTest G (G.source (cut R) L) L D) L D := by
  rw [Expansion.identity hν hρ hA (cut_smooth R).continuous (cut_compact hR) hl hb]
  unfold Expansion.vary
  simp only [Surface.reading,Tangent.effect,Tangent.read,
    Reference.speed,zero_mul,add_zero]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Drive
end
