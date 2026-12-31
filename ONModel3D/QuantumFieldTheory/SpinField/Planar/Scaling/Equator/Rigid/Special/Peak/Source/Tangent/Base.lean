module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Arrival
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tangent.Joint

/-! The optical variable may vary independently of the source.
Only the length at the two endpoints enters this limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tangent

open Filter MeasureTheory Real Set Stress.Fixed Cloud
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Expansion (affine Sites Along)
open Critical
open scoped Topology

structure Base (u : Ultrafilter ℕ) (F : ℕ → Frame) (z : ℕ → Site)
    (B : ℝ) (f : ℕ → Point 2 → ℝ) (p : Point 2 → ℝ) : Prop where
  applied : ∀ᶠ i in u, Decay.Applied B (f i)
  start : tracks u f p
  zero : Varies u f 0
  endpoint : Varies u f (fun i => (F i).position (z i))

structure Trace (u : Ultrafilter ℕ) (F : ℕ → Frame) (z : ℕ → Site)
    (b : ℕ → Point 2 → ℝ) (y : Point 2) (D : Point 2 → ℝ) : Prop where
  origin : Tendsto (fun i => b i 0) u (𝓝 (D 0))
  other : Tendsto (fun i => b i ((F i).position (z i))) u (𝓝 (D y))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B C : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {a r x l v w : ℕ → ℝ} {φ : ℝ → ℝ} {z : ℕ → Site}
    {f b ω : ℕ → Point 2 → ℝ} {y : Point 2} {p D L : Point 2 → ℝ}

theorem Base.constant (h : Base u F z B f p) : Along u F z B f 0 p 0 := by
  have hh (q : ℕ → Point 2) : Varies u 0 q := by
    refine ⟨1,one_pos,0,le_rfl,1,one_pos,?_⟩
    exact Eventually.of_forall fun _ _ _ => by simp
  exact ⟨h.applied.mono (fun _ hi _ _ => by simpa [affine] using hi),h.start,
    fun _ _ _ => tendsto_const_nhds,h.zero,hh _,h.endpoint,hh _⟩

theorem Trace.add (hs : Sites u F l v w z ω y L) (h : Trace u F z b y D) :
    Sites u F l v w z (ω+b) y (L+D) :=
  { hs with origin := hs.origin.add h.origin, other := hs.other.add h.other }

theorem Trace.sub (hs : Sites u F l v w z ω y L) (h : Trace u F z b y D) :
    Sites u F l v w z (ω-b) y (L-D) :=
  { hs with origin := hs.origin.sub h.origin, other := hs.other.sub h.other }

variable (h : Route u F ν a r x l C φ) (A : Mixed.Table u ν (time F) (Reference.reading F a))

include h

theorem convergence (hs : Sites u F l v w z ω y L) (hf : Base u F z B f p) :
    Tendsto (fun i => (F i).pair (v i) (w i) (z i) (f i) (ω i)/a i^2)
      u (𝓝 (compactPair A φ p L 0 y)) := by
  simpa only [affine,zero_smul,add_zero] using hf.constant.pointwise h A hs (t := 0) (by simp)

include A

theorem bounds (hs : Sites u F l v w z ω y L) (hf : Base u F z B f p) :
    ∃ M N : ℝ, ∀ᶠ i in u, Joint (F i) (a i) (v i) (w i) (z i) (f i) (ω i) M N := by
  obtain ⟨S,d,_,hd⟩ := Expansion.arrival h A hs hf.constant
  refine ⟨single S d,double S d,?_⟩
  filter_upwards [hd] with i hi
  simpa only [affine,zero_smul,add_zero] using joint S (h.setup.state i) hi (t := 0) (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tangent
end
