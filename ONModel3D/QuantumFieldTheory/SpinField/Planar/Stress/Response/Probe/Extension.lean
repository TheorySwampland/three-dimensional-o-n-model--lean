module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Detector.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux

/-! Appending two actual lattice probes to a finite measurement design.
A spare color at each of the two marked positions carries pure noise.
The probe scale c is arbitrary and the same in both channels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh


variable {I : Type} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {x y : Point 2} {u : Test}

/-- Velocity for a physical translation of the radial window.
Rotations around the probe's own center give zero. -/
def moving (z : Spacing → Spacing) (b : Spacing) (h : ℝ)
    (p : Point 2) (a : Posterior.Axis) : Observable :=
  if a.1 = 0 then speed z b h a.2 p else 0

/-- Ordinary entries are carried unchanged, including their labels. -/
def extend (T : Grid.Table I) (z : Spacing → Spacing) (b : Spacing) (h c : ℝ)
    (x y : Point 2) : Grid.Table (I ⊕ Fin 2) where
  root := Sum.inl T.root
  pos := Sum.elim T.pos ![x,y]
  signal j := Sum.elim (fun i => T.signal (i,j.2))
    (fun i => if j.2 = 0 then c • signal z b h (![x,y] i) else 0) j.1
  velocity i a j := Sum.elim (fun i => T.velocity i a j)
    (fun i => if j = 0 then c • moving z b h (![x,y] i) a else 0) i

/-- All moments for a finite table, including the position derivatives. -/
structure FiniteMoment (ν : ProbabilityMeasure (SpinConfiguration 2))
    (T : Grid.Table I) : Prop where
  signal : ∀ i, Posterior.Window ν (T.signal i)
  velocity : ∀ i a j, Posterior.Window ν (T.velocity i a j)

theorem of_continuous {X : Observable} (hX : Continuous X) : Posterior.Window ν X :=
  ⟨hX.measurable, fun d => (hX.abs.pow d).integrable_of_hasCompactSupport (.of_compactSpace _)⟩

theorem continuous_moving (z : Spacing → Spacing) (b : Spacing) (h : ℝ)
    (p : Point 2) (a : Posterior.Axis) : Continuous (moving z b h p a) := by
  unfold moving
  split
  · exact (continuous_speed _ _ _ _).comp (continuous_const.prodMk continuous_id)
  · exact continuous_const

theorem continuous_slice {F : Point 2 → Observable} (hf : Continuous F.uncurry) (p : Point 2) :
    Continuous (F p) :=
  hf.comp (show Continuous (fun σ : SpinConfiguration 2 => (p, σ)) from
    (continuous_const.prodMk continuous_id))

theorem FiniteMoment.extend {T : Grid.Table I} (hT : FiniteMoment ν T)
    (z : Spacing → Spacing) (b : Spacing) (h c : ℝ) (x y : Point 2) :
    FiniteMoment ν (Probe.extend T z b h c x y) := by
  constructor
  · rintro ⟨i|i, j⟩
    · exact hT.signal (i,j)
    simp only [Probe.extend, Sum.elim_inr]
    split
    · exact (Posterior.Window.const ν c).mul
        (of_continuous (continuous_slice (continuous_signal z b h) (![x,y] i)))
    · exact Posterior.Window.const ν 0
  · rintro (i|i) a j
    · exact hT.velocity i a j
    simp only [Probe.extend, Sum.elim_inr]
    split
    · exact (Posterior.Window.const ν c).mul
        (of_continuous (continuous_moving z b h (![x,y] i) a))
    · exact Posterior.Window.const ν 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
