module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Coin

/-! The grouped record carries the fine law as its first marginal.
Take all energy cuts and central test cuts on this original marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Meet.Taylor (table)
open Real (exp)
open scoped Classical

variable {A U : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] {m N r k d s : ℕ} {P : Precision} {δ D : ℝ} {H : Layers A}
    {q : Letters A} (hq : ∀ S x, 0 < entries q S x) (K : Word A m → Law U)

def record (N : ℕ) := tape (blockTable q hq m N) K

theorem marginal (N : ℕ) :
    Image (record hq K N) (table q hq (box (combine N m))) Fibre.fine :=
  (tape_first _ _).comp
    (image_equiv (Recovery.Layer.Band.Tree.group A N m).symm fun _ => rfl)

theorem restriction (hh : Homogeneous q) (h : s ≤ N) :
    Image (record hq K N) (record hq K s) (extract h) := by
  change Image _ _ (Meet.Reading.project (box_subset h))
  rw [← crop_zero]
  exact history_crop hq hh _ K

theorem cut_panel (hh : Homogeneous q) (hk : 0 < k) (hd : 0 < δ) (hD : D ≤ P.H)
    (hf : Decays q ((P.reserve+1)*k) δ D H) (he : exp (-(δ*r)) ≤ P.E)
    (hr : r ≤ combine N m/16) (hN : Within P (combine N m)) (d : ℕ) :
    Fibre.Cut P (record hq K N) k (energy H (combine N m) ∘ Fibre.fine)
      (panel P H r (∅ : Finset (Fin (d+1)))) := by
  refine ⟨fun x => ?_,?_⟩
  · rw [empty P H d hr]
    exact (energy_bound hN H r _).trans (P.pow_mono (by decide))
  simp only [empty P H d hr,Function.comp_apply]
  exact ((marginal hq K N).moment
    (fun y => energy H (combine N m) y - energy (stub P H r) (combine N m) y)).mpr
    ((energy_error hq hh hk hd hD hf he hN).relax (by decide))

def root (P : Precision) (H : Layers A) (hr : r ≤ N) (x : Word (Word A m × U) N) :=
  central m r (trimLayer P H) (extract (combine_mono m hr) (Fibre.fine x))

theorem cut_root (hh : Homogeneous q) (hk : 0 < k) (hd : 0 < δ) (hD : D ≤ P.H)
    (hf : Decays q ((P.reserve+1)*k) δ D H) (he : exp (-(δ*r)) ≤ P.E)
    (hr : r ≤ N) (hN : Within P (combine N m)) :
    Fibre.Cut P (record hq K N) k (central m N H ∘ Fibre.fine)
      (root P H hr) := by
  refine ⟨fun x => ?_,?_⟩
  · unfold root central
    refine le_trans (P.sum_bound _ ?_ (n := 3) ?_) (P.pow_mono (by decide))
    · rw [card_univ,Fintype.card_coe]
      exact (hN.lower (Nat.le_add_left _ _)).volume
    exact fun v _ => partial_bound P (hN.lower (hr.trans (le_combine N m))).length H _
  exact ((marginal hq K N).moment (fun x => central m N H x -
    central m r (trimLayer P H) (extract (combine_mono m hr) x))).mpr
      ((central_error hq hh hk hd hD hf he hr hN).relax (by decide))

omit [Fintype A] [Fintype U] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem root_project (hr : r ≤ s) (h : s ≤ N) (P : Precision) (H : Layers A) :
    (root P H (hr.trans h) : Word (Word A m × U) N → ℝ) = root P H hr ∘ extract h := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring
end
