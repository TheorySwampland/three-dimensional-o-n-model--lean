module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Continuous

/-! Local convergence can be checked before constructing the inverse
response. In particular the box used to center a panel stays fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Carrier.Contact (Words Follows)
open Spectrum (Base Admitted)
open Joining.Lifting (Frame)
open scoped Classical Topology Ring

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m n N k a : ℕ} {q : Letters A} {L : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {x : Base β L q}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {C H c d e : ℝ}
    {I : Type} {l : Filter I} {p : I → Letters A} {y : ∀ i, Base β L (p i)}
    {M : ℕ → Hilbert q →ₗ[ℝ] F} {R : ∀ i, ℕ → Hilbert (p i) →ₗ[ℝ] F}

def Varies (l : Filter I) (M : ℕ → Hilbert q →ₗ[ℝ] F)
    (R : ∀ i, ℕ → Hilbert (p i) →ₗ[ℝ] F) : Prop :=
  ∀ (r : ℕ) (g : I → Word A r → ℝ) (f : Word A r → ℝ), Tendsto g l (𝓝 f) →
    Tendsto (fun i => R i r ((Hilbert.tests (p i)).expand (box r) (g i))) l
      (𝓝 (M r ((Hilbert.tests q).expand (box r) f)))

theorem Varies.coordinates {f : Frame x F} {g : ∀ i, Frame (y i) F}
    {u : f.Coordinates a N C} {v : ∀ i, (g i).Coordinates a N C}
    (h : Varies l M R) (he : u.read = M) (hi : ∀ i, (v i).read = R i) :
    Lifting.Frame.LocalLimit l u v := by
  intro r a b ha
  simp only [he,hi]
  exact h r a b (tendsto_pi_nhds.mpr ha)

theorem Varies.panel (h : Varies l M R) (hp : Words l p q)
    (w : Panel β F N) (x : Base β L q) (y : ∀ i, Base β L (p i)) (z : F) :
    Tendsto (fun i => R i N (w.seed (y i) z)) l (𝓝 (M N (w.seed x z))) := by
  simp only [Panel.seed_eq,Passage.centered]
  refine h N _ _ (tendsto_pi_nhds.mpr fun _ => ?_)
  exact tendsto_const_nhds.add (tendsto_finsetSum _ fun b _ =>
    (hp (box N) b).mul_const (w.value z b)).neg

variable [FiniteDimensional ℝ F]

theorem Varies.regular [l.NeBot] (h : Varies l M R) (hp : Words l p q)
    (w : Panel β F N) (x : Base β L q) (y : ∀ i, Base β L (p i))
    (he : ∀ z, M N (w.seed x z) = z) :
    Tendsto (fun i => w.back (y i) (R i N)) l (𝓝 1) ∧
      ∀ᶠ i in l, w.Right (y i) (R i N) (‖(1 : F →L[ℝ] F)‖ + 1) := by
  apply w.regular_limit y (fun i => R i N)
  intro z
  simpa only [he] using h.panel hp w x y z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
