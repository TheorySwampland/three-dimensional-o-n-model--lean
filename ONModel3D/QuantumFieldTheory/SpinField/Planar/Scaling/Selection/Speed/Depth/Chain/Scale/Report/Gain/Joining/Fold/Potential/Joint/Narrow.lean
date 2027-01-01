module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Lift

/-! Read a covariance at its original radius after placing both tests in the common panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical
open UniqueCFT.Report (Law)
open Reference
open Meet.Taylor (table)
open Meet.Terminal (support)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine le_combine)
open Update.Ring (combine_mono)
open Recovery.Letter (Word)
open Reverse (Test lift)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Posterior (channel tableAt background crop)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {n N m s k r : ℕ} {p : Letters A} (hp : ∀ S x, 0 < entries p S x)
    {F : ℕ → Reverse.Row A s} {B E : ℝ}

local notation "read₀" => Advance.weighted (Update.average hp s) F
local notation "μ" => table p hp (box N)

theorem cropped_pair (hN : N ≤ s) (hn : n ≤ N)
    (f : Test A n) (g : Word A n → Direction) :
    covariance μ (rows hp F hN) (lift hn f) (crop hn g) =
      pair (fun u => read₀ (crop (hn.trans hN) u)) f g := by
  rw [covariance,rows_read,rows_read,rows_read,rows_read]
  rfl

theorem narrow (hN : N ≤ s) (hn : n ≤ N) (hr : 0 < r)
    (hF : Measures μ k r B (rows hp F hN))
    {f : Test A n} (hf : ∀ x, |f x| ≤ 1)
    {g : Word A n → Direction} {G : Word A N → Direction}
    (hG : Posterior.Envelope p k r E (G - crop hn g)) :
    testNorm k 1 (covariance μ (rows hp F hN) (lift hn f) G -
      pair (fun u => read₀ (crop (hn.trans hN) u)) f g) ≤
      2*(B*(((k:ℝ)+1)*E)*B) := by
  rw [← cropped_pair hp hN hn f g]
  exact perturb hF (fun _ => hf _) (hG.jet hp hr)

variable {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem lift_mean [Nonempty A] (hn : n ≤ N) (f : Test A n) :
    (fun x => (channel hc N x).mean (lift hn f)) =
      lift (combine_mono m hn) (fun x => (channel hc n x).mean f) := by
  have hs := Finset.Subset.trans (support hc n) (Critical.Cut.box_subset (combine_mono m hn))
  exact funext fun x => fine_read (support hc N) (Critical.Cut.box_subset hn) hs x f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
