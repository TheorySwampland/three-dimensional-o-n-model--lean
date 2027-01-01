module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Cut.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Cut.Payment


/-! Choose a single family of short local potentials for the real moving row. The same upper bound on local moments works at every desired test accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Cut

open Marginal
open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Meet.Green (discount discount_pos discount_one)
open Meet.Reading (positive Hilbert)
open Meet.Taylor (table)
open Jet (Fields Laws Solvers)
open Update.Ring (Step)
open Word.Arm (Sampling)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k r : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l g : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w : Solvers q S X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

variable (b : Jet.Series g R β hc hκ hq hh D hN hs u w r₀ Y F)

open Meet (window PositiveScale)
open Meet.Trajectory (Position Growth)
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)

variable {a : ℕ → ℝ} (ha : PositiveScale l a)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ)))}
    (hg : Growth l (fun s => layer (T s)))

variable {w₀ J : ℕ → ℝ}

include b ha hg in
theorem result (hw : PositiveScale g w₀) (hJ : Depth.Common g w₀ J) (hl : l ≤ g)
    (k B : ℕ) (hB : 1 ≤ B) :
    ∃ C > (0:ℝ), ∀ M : ℕ, ∀ᶠ s in l,
      ∀ z : ℤ, (z.natAbs:ℝ) ≤ B * window a s → z.natAbs ≤ Meet.Weight.actual w₀ J s →
      ∀ x, ‖x‖ ≤ 1 →
        let t := move z s
        let N := ⌈exp (B * window a s)⌉₊
        let n := ⌈window a s^2⌉₊
        Fits (q t (R t)) (positive (hq t (R t)) hκ) k N n
          (Field.actual hκ hq R Y u T k s z x) (exp (C*window a s)) (a s^M) := by
  obtain ⟨δ,hδ,D',hD,h⟩ := indexed b ha hg hw hJ hl k B _ (two k)
  obtain ⟨C,hC,hp⟩ := payment ha hB hδ (Shift.Scale.positive l a hD.le) k
  refine ⟨C,hC,fun M => ?_⟩
  filter_upwards [h,hp M] with s hs he z hz hi x hx
  exact fits _ (hh _ _) hδ (Real.exp_pos _) (hs z hz hi x hx) he.1 he.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Cut
end
