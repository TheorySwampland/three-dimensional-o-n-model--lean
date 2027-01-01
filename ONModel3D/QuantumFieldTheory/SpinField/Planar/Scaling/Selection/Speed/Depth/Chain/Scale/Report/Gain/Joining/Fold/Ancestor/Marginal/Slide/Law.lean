module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Slide.Shuffle


/-! Move a record without changing its information. In the new labels the inner observation is an ordinary restriction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Slide

open Finset UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract group le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics (mem_move)
open Actual.Update
open Actual.Update.Ring
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A X U Z : Type} {m N n s l r a d k : ℕ} {u v : Site}
    {h : τ u (box s) ⊆ box N} {hs : s ≤ N}
    {b : X → Z} {P : Precision}
    {H : Layers A} {R : Finset (Fin (d+1))}

variable {e : Equiv.Perm ↥(box N)}

def image [Fintype X] (p : Law (Word X N)) (e : Equiv.Perm ↥(box N)) : Law (Word X N) where
  mass x := p.mass ((turn X e).symm x)
  positive _ := p.positive _
  total := (Equiv.sum_comp (turn X e).symm p.mass).trans p.total

theorem image_turn [Fintype X] (p : Law (Word X N)) (e : Equiv.Perm ↥(box N)) :
    Image p (image p e) (turn X e) := by
  refine image_equiv _ fun x => ?_
  change p.mass x = p.mass ((turn X e).symm (turn X e x))
  rw [Equiv.symm_apply_apply]

theorem image_back [Fintype X] (p : Law (Word X N)) (e : Equiv.Perm ↥(box N)) :
    Image (image p e) p (turn X e).symm :=
  image_equiv _ fun _ => rfl

theorem expect_turn [Fintype X] (p : Law (Word X N)) (e : Equiv.Perm ↥(box N))
    (b : X → Z) (f : Word X N → ℝ) (x : Word X N) :
    Chain.Scale.Report.Gain.Carrier.Balance.expect (image p e) (terminal b)
      (f ∘ (turn X e).symm) x =
    Chain.Scale.Report.Gain.Carrier.Balance.expect p (terminal b) f ((turn X e).symm x) := by
  rw [← (image_back p e).fibre]
  have he (y : Word X N) :
      (terminal b ∘ (turn X e).symm) y = (terminal b ∘ (turn X e).symm) x ↔
        terminal b y = terminal b x :=
    by
      change (turn Z e).symm (terminal b y) = (turn Z e).symm (terminal b x) ↔ _
      exact (turn Z e).symm.injective.eq_iff
  simp only [expect_eq,Chain.Scale.Report.Gain.Carrier.Balance.weight,Meet.Prefix.collect]
  refine congrArg₂ (· / ·) (sum_congr ?_ (fun _ _ => rfl)) (sum_congr ?_ (fun _ _ => rfl))
  all_goals
    ext y
    simp only [mem_filter,he]

theorem response_turn [Fintype X] (p : Law (Word X N)) (e : Equiv.Perm ↥(box N))
    (b : X → Z) (E f : Word X N → ℝ) (d : ℕ) (x : Word X N) :
    Fibre.response (image p e) (terminal b) d (E ∘ (turn X e).symm) (f ∘ (turn X e).symm) x =
      Fibre.response p (terminal b) d E f ((turn X e).symm x) := by
  have he (g : Word X N → ℝ) :
      Fibre.raw (image p e) (terminal b) (E ∘ (turn X e).symm) (g ∘ (turn X e).symm) x =
      Fibre.raw p (terminal b) E g ((turn X e).symm x) := by
    ext i
    rw [Fibre.raw,Fibre.raw,Meet.Taylor.series_coeff,Meet.Taylor.series_coeff]
    exact expect_turn p e b (fun y => g y * (E y^i / i.factorial)) x
  exact congrArg (PowerSeries.coeff d) (congrArg₂
    (fun v w : PowerSeries ℝ => v*w⁻¹) (he f) (he 1))

theorem Fits.restrict [Fintype X] {p : Law (Word X N)} {q : Law (Word X s)}
    (he : Fits u s e) (hs : s ≤ N) (hi : Image p q (crop h)) :
    Image (image p e) q (extract hs) := by
  have ht := (image_back p e).comp hi
  rwa [show crop h ∘ (turn X e).symm = extract hs from funext (he.crop_eq h hs)] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Slide
end
