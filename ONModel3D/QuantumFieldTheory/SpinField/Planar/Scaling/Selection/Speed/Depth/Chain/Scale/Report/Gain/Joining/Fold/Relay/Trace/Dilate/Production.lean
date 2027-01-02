module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Dilate.Moment

/-! Both separation estimates use the larger height threshold. Their precision is selected before the annuli and the private tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate

open Critical Filter Finset Real Reference WordJet TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Fold.Lag.Endcap.Domain (budget)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m B c j k : ℕ} {K : Channel (width m) A}
    {l : Filter ℕ} {T : ℕ → ℕ} {U : ℤ → Expansion ℕ A X}

theorem variation (h : Survey.Independence l T K U) (hc : 1 ≤ c) :
    Survey.Independence l (depth c T) K (U ∘ layer c) := by
  intro M B
  refine later_iff.mp ?_
  filter_upwards [(lower hc).eventually (later_iff.mpr (h (M*(2*c)) (budget B (2*c)))),
    late_high.eventually (level hc)] with z hs hj t H u hH ht hh hu S hS a I J _ _ F G hg
  change Survey.shellVariation K a F G U z.1 (layer c (-(z.2:ℤ))) ≤ _
  rw [at_layer]
  exact (hs t H u ((Nat.pow_le_pow_left (Nat.div_le_self ..) _).trans hH)
    (ht.trans (hj.scale B)) (hh.trans (hj.extent B)) (hu.trans (hj.extent B)) S
    (hS.trans (hj.window B)) a F G hg).trans (hj.error M)

theorem split (h : Survey.Separation l T K U) (hc : 1 ≤ c) :
    Survey.Separation l (depth c T) K (U ∘ layer c) := by
  intro k p M B hp
  refine later_iff.mp ?_
  filter_upwards [(lower hc).eventually
    (later_iff.mpr (h k p (M*(2*c)) (budget B (2*c)) hp)),
    late_high.eventually (level hc)] with z hs hj x hx t H u hH ht hh hu S hS a I J _ _ F G hg
  change Survey.determinant K a F G U z.1 (layer c (-(z.2:ℤ))) x k p ≤ _
  rw [at_layer]
  exact (hs x hx t H u ((Nat.pow_le_pow_left (Nat.div_le_self ..) _).trans hH)
    (ht.trans (hj.scale B)) (hh.trans (hj.extent B)) (hu.trans (hj.extent B)) S
    (hS.trans (hj.window B)) a F G hg).trans (hj.error M)

theorem production (h : Production l T K U) (hc : 1 ≤ c) :
    Production l (depth c T) K (U ∘ layer c) :=
  ⟨broad h.broad hc,sparse h.sparse hc,variation h.variation hc,split h.split hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate
end
