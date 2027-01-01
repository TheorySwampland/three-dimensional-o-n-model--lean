module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window


/-! Select the shifted central problem only where the requested position is also in the common physical window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field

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

theorem indexed_event (ht : ∀ i : ℕ → ℤ, Tendsto (fun s => Row.index w₀ J s (i s)) l g)
    {P : ℕ → Prop} (h : ∀ᶠ t in g, P t) (ha : PositiveScale l a) (B : ℕ) :
    ∀ᶠ s in l, ∀ z : ℤ, (z.natAbs:ℝ) ≤ B * window a s → z.natAbs ≤ Meet.Weight.actual w₀ J s →
      P (move z s) := by
  refine select ha B fun i => ?_
  filter_upwards [(ht i.val).eventually h] with s hs hi
  change P (Row.index w₀ J s (i.val s)) at hs
  rwa [Row.index,ite_eq_left hi] at hs

include b ha hg in
theorem indexed (hw : PositiveScale g w₀) (hJ : Depth.Common g w₀ J) (hl : l ≤ g)
    (k B r : ℕ) (hr : 2 ≤ r) :
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ z : ℤ, (z.natAbs:ℝ) ≤ B * window a s → z.natAbs ≤ Meet.Weight.actual w₀ J s →
        ∀ x, ‖x‖ ≤ 1 → ∀ j < k, Decays (q (move z s) (R (move z s))) r δ
          (exp (C * window a s)) (actual hκ hq R Y u T k s z x j) := by
  obtain ⟨δ,hδ,C,hC,P,hP,h⟩ := selected b ha
    (Q := fun s z => Window.direction T (fun _ => z) s)
    (fun i => Window.mild hg ha i) k B r hr
  refine ⟨δ,hδ,C,hC,?_⟩
  filter_upwards [h,indexed_event (Row.index_limit hw hJ hl) hP ha B] with s hs hp z hz hi
  exact hs (move z s) (hp z hz hi) z hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field
end
