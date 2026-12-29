module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Adjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Cost

/-! Evaluate the aggregate variation using the same finite box
at every step. The test starts on the prescribed smaller cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation

open Reference Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (cubes record positive project)
open Meet.Clipping (direct)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : ℕ} {K : Channel (width r) A} {p q : ℕ → Letters A}
    {d M κ : ℝ} {k J a n t s N N₀ : ℕ}

def read (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
    (hq : ∀ j, Lower (q j) κ) (h : N ≤ s) (t : ℕ) (p : ℕ → Letters A)
    (f : (↥(box N) → A) → ℝ) :=
  expansion hκ hq (Critical.Cut.box_subset (Tree.le_combine s r)) (Meet.Terminal.support hc s)
    (fun x => f (project (Critical.Cut.box_subset h) x)) p t

theorem read_bound (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
    (hp : ∀ j, Lower (p j) κ) (hq : ∀ j, Lower (q j) κ)
    (h : N ≤ s)
    (hs : ∀ j < t, K.push (p j) = p (j+1) ∧ K.push (q j) = q (j+1))
    {u : ℝ} (hr : (k:ℝ).HolderConjugate u) (hJ : k ≤ J) (hd : 0 < d)
    (ha : ∀ j < t, distance (2*J) a (p j) (q j) ≤ d)
    {f : (↥(box N) → A) → ℝ}
    (hf : mixtureMoment (record (p 0) (q 0) (box N)) u f ≤ 1)
    (hb : ∀ x, |f x| ≤ d ^ (-(N₀:ℝ))) :
    |direct (record (p 0) (q 0) (box N)) f - read hc hκ hq h t p f| ≤
      t * cost κ J a N₀ (Tree.combine s r) d := by
  have he := telescope hκ hq (fun x => f (project (Critical.Cut.box_subset h) x)) hp
    (Critical.Cut.box_subset (Tree.le_combine s r)) (Meet.Terminal.support hc s) hs hr hJ hd ha
    (rpow_lift_le_two (p := p 0) (positive (hq 0) hκ) (Critical.Cut.box_subset h) hf)
    (fun x => hb (project (Critical.Cut.box_subset h) x))
  dsimp only at he
  erw [direct_lift (p 0) (q 0) (Critical.Cut.box_subset h) f] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation
end
