module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Lift

/-! Identify all positive coefficients of a constant panel test with the measured row at the same time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Forward

open Finset Filter PowerSeries Reference
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Jet (Fields Laws Solvers)
open Selection.Speed.Depth.Radial.Magnetic.Word.Arm (Sampling)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {N m : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {g : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w : Solvers q S X}
    (b : Jet.Series g R β hc hκ hq hh D hN hs u w r₀ Y F)

include b in
theorem endpoint (d : ℕ) :
    ∀ᶠ s in g, ∀ i ≤ 2*R s, ∀ x : X, ∀ n, ∀ hn : n ≤ S s, ∀ f : Reverse.Test A n,
      Window.evaluate n f
          ((Ray.row (directions X) (fun p y => F s y p i)).terms (d+1) (fun _ => x)) =
        coeff (d+1) (panel_read hκ hq F s x i hn (fun z => C (f z))) := by
  obtain ⟨_,_,_,hb⟩ := (b.stage d).backward b.built
  obtain ⟨_,_,hb⟩ := hb 1 one_pos _ (Jet.maximum_pos (u d))
  filter_upwards [hb] with s hb i hi x n hn f
  have hu : Ray.unit (fun y => F s y d i) :=
    fun y hy => (hb y (Jet.factor_le _ _ hy) i hi).zero
  have hg := ((b.built s).backward d i).law (u d)
  rw [Coordinate.restored (G := fun p y => F s y p i) hn f x d hu hg]
  exact (weighted_real (Update.average (Meet.Reading.positive (hq s i) hκ) (S s))
    (fun p => F s x p i) (Reverse.lift hn f) d).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Forward
end
