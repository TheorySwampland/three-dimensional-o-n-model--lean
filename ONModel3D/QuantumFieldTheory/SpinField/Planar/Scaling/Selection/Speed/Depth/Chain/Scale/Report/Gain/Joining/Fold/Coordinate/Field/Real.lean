module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Energy


/-! Apply the same change of coordinates to every observable of the selected moving row. The linked identity has no size or position restriction. -/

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

def actual (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (R : ℕ → ℕ) (Y : Fields X q) (u : ∀ i, Sampling X (i+1))
    (T : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ))))
    (k s : ℕ) (z : ℤ) (x : X) :=
  change u (tableAt hκ hq R Y (move z s)) (Window.direction T (fun _ => z) s) k x

include b

theorem real_link (T : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ))))
    (k s : ℕ) (z : ℤ) (x : X) (M : ℕ) (y : Word A M) :
    Grade.linked k (energySeries (actual hκ hq R Y u T k s z x) M y,
      fun t => energySeries (fun i => tableAt hκ hq R Y (move z s) i
        (curve k (Window.direction T (fun _ => z) s) x t)) M y) :=
  energy_link u (tableAt hκ hq R Y (move z s)) _ (fun i _ => graded b _ i) x M y

include ha hg in
theorem real (ht : ∀ i : Position l a, Tendsto (fun s => move (i.val s) s) l g)
    (k B r : ℕ) (hr : 2 ≤ r) :
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ z : ℤ, (z.natAbs:ℝ) ≤ B * window a s →
        ∀ x, ‖x‖ ≤ 1 → ∀ j < k, Decays (q (move z s) (R (move z s))) r δ
          (exp (C * window a s)) (actual hκ hq R Y u T k s z x j) := by
  obtain ⟨δ,hδ,C,hC,P,hP,h⟩ := selected b ha
    (Q := fun s z => Window.direction T (fun _ => z) s)
    (fun i => Window.mild hg ha i) k B r hr
  refine ⟨δ,hδ,C,hC,?_⟩
  filter_upwards [h,shift ha B ht hP] with s hs hp z hz
  exact hs (move z s) (hp z hz) z hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field
end
