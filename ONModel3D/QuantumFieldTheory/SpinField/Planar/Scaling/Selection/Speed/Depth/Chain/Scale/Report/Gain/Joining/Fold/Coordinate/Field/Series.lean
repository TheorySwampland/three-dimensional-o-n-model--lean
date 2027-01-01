module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Select
import Mathlib.Tactic.Positivity

/-! Use the central time of the shifted physical problem. No discount in the position is needed at this time. -/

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
open Meet.Trajectory (Position)
open Meet.Green (Controlled)

def tableAt (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (R : ℕ → ℕ) (Y : Fields X q) (t : ℕ) (i : ℕ) (x : X) :=
  Jet.layers hκ (hq t) (Y t x) i (R t)

include b in
theorem graded (t i : ℕ) : Jet.Graded (i+1) (tableAt hκ hq R Y t i) :=
  ((b.built t).forward i (R t)).map (Jet.canonical (positive (hq t (R t)) hκ))

variable {a : ℕ → ℝ} (ha : PositiveScale l a)
    {Q : ℕ → ℤ → FormalMultilinearSeries ℝ X X}
    (hQ : ∀ i : Position l a, Controlled l a (fun s => Q s (i.val s)))

include b ha hQ in
theorem selected (k B r : ℕ) (hr : 2 ≤ r) :
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∃ P : ℕ → Prop, (∀ᶠ t in g, P t) ∧
      ∀ᶠ s in l, ∀ t, P t → ∀ z : ℤ, (z.natAbs:ℝ) ≤ B * window a s →
        ∀ x, ‖x‖ ≤ 1 → ∀ j < k, Decays (q t (R t)) r δ (exp (C * window a s))
          (change u (tableAt hκ hq R Y t) (Q s z) k x j) := by
  obtain ⟨δ,hδ,hv⟩ := Marginal.Series.forward b k r hr
  obtain ⟨M,hM,h⟩ := hv 1 one_pos
  let P (t : ℕ) := ∀ i < k, ∀ x, ‖x‖ ≤ 1 →
    Decays (q t (R t)) r δ M (tableAt hκ hq R Y t i x)
  have hM' := zero_lt_one.trans_le hM
  have h₀ := number_nonneg u k
  refine ⟨δ,hδ,number u k+1+M+0,by positivity,P,?_,?_⟩
  · filter_upwards [h] with t ht i hi x hx
    simpa only [tableAt,discount,sub_self,Int.natAbs_zero,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
      using ht x hx (R t) (by omega) i hi
  filter_upwards [bounded u ha hQ k B,ha.large] with s hb hs t ht z hz x hx j hj
  refine (decays u _ _ (by omega : 1 ≤ r) hM'.le x ht (hb z hz x hx j hj)).mono
    le_rfl le_rfl ?_
  simpa [discount] using fee u k 0 hM hs (z := 0) (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field
end
