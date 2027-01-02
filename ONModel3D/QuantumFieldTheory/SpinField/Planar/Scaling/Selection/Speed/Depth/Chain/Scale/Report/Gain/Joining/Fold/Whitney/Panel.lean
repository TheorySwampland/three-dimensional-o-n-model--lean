module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Collect

/-! The smaller of the two panels supports the same route, and is wider than every fixed inverse power of the testing scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open Filter Finset Reference MeasureTheory Asymptotics
open Meet (PositiveScale window depth)
open Meet.Trajectory (Position)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report (layers gap)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Joining.Passage (ComparisonData)
open Actual.Residual (slice after view atOffset slot unitScale)
open Actual.Inset (RouteTo)
open Actual.Overlap (Setting Wide)
open Actual.Update (Layers)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m n N L : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {r : Route A (Recovery.Letter.Word A m)} {μ : Schedule}
    {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l g : Filter ℕ} {y w : ℕ → ℝ}
    {S S' R a j j' : ℕ → ℕ} {Z : ℕ → Letters A} {v : Letters A}
    {p q : Time → Letters A} {f : ℕ → Layers A} {D : Detector A X} {x : ℕ → X}

omit [Nonempty A] in
theorem cut_route (u : RouteTo ν hc κ ε L g Z l y q S)
    (v : RouteTo ν hc κ ε L g Z l y p S') :
    RouteTo ν hc κ ε L g Z l y q (fun s => min (S s) (S' s)) := by
  refine ⟨u.lower,u.homogeneous,fun T => ?_⟩
  obtain ⟨b,hb,hd,h₁⟩ := u.enter T
  obtain ⟨_,_,_,h₂⟩ := v.enter T
  refine ⟨b,hb,hd,?_⟩
  filter_upwards [h₁,h₂] with s h₁ h₂
  refine ⟨?_,h₁.2⟩
  rw [Nat.cast_min,← min_add_add_left]
  exact le_min h₁.1 h₂.1

theorem cut_room (u : window y =o[l] fun s => (R (j s):ℝ))
    (v : window y =o[l] fun s => (R (j' s):ℝ)) :
    window y =o[l] fun s => (smaller R j j' s:ℝ) := by
  refine IsLittleO.of_bound fun c hc => ?_
  filter_upwards [u.bound hc,v.bound hc] with s h₁ h₂
  unfold smaller
  rcases le_total (R (j s)) (R (j' s)) with hh|hh
  · rwa [min_eq_left hh]
  rwa [min_eq_right hh]

theorem cut_large (u : ∀ᶠ s in l, Real.exp (2*R (j s)) ≤ 1 + (S (j s):ℝ))
    (v : ∀ᶠ s in l, Real.exp (2*R (j' s)) ≤ 1 + (S (j' s):ℝ)) :
    ∀ᶠ s in l, Real.exp (2*smaller R j j' s) ≤ 1 + (smaller S j j' s:ℝ) := by
  filter_upwards [u,v] with s hu hv
  unfold smaller
  conv_rhs => rw [Nat.cast_min,← min_add_add_left]
  exact le_min ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (min_le_left ..)) two_pos.le)).trans hu)
    ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (min_le_right ..)) two_pos.le)).trans hv)

variable {Z₀ : ℕ → ℕ → Letters A}

omit [Nonempty A] in
theorem panel_wide (u : Actual.Geometry.Chosen ν hc ε κ L g w Z N R S a)
    (t : occurrence l g y R j p Z₀) (t' : occurrence l g y R j' q Z₀) :
    Wide l y (smaller S j j') := by
  unfold occurrence at t t'
  exact Actual.Stream.wide t.scale (cut_room t.room t'.room)
    (cut_large (t.tends.eventually (u.large.mono fun _ h => h.2.2))
      (t'.tends.eventually (u.large.mono fun _ h => h.2.2)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
