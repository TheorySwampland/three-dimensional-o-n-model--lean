module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Trim.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Slide.Port


/-! Use the true sum of partial potentials on the retained sites of the smaller panel and count its clipping error on the fine marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Trim

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract group le_combine child)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics (mem_move)
open Actual.Update
open Actual.Update.Ring
open Meet.Taylor (table)
open Real (exp)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A U I : Type} {m N n s r d k : ℕ} {u v : Site}
    {P : Precision} {H : Layers A} {δ D : ℝ}

def limited (V : Finset Site) (H : Layers A) (s : ℕ) (x : Word A s) :=
  ∑ v ∈ V, Node.tick H s x v

theorem limited_full (H : Layers A) (m s : ℕ) :
    limited (full m s) H (combine s m) = energy H (combine s m) :=
  funext fun _ => (Node.tick_sum H _ _).symm

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype U]
    {q : Letters A} (hq : ∀ S x, 0 < entries q S x) (J : Word A m → Law U)

theorem limited_cut (hh : Homogeneous q) (hk : 0 < k) (hd : 0 < δ) (hD : D ≤ P.H)
    (hf : Decays q ((P.reserve+1)*k) δ D H) (he : exp (-(δ*r)) ≤ P.E)
    (hr : r ≤ combine s m/16) (hs : Within P (combine s m))
    {V : Finset Site} (hV : V ⊆ full m s) (d : ℕ) :
    Fibre.Cut P (record hq J s) k (limited V H (combine s m) ∘ Fibre.fine)
      (masked P H r (∅ : Finset (Fin (d+1))) V) := by
  let G (x : Word A (combine s m)) := ∑ v ∈ V, cellValue P H r x v
  have hg : (masked P H r (∅ : Finset (Fin (d+1))) V : Word (Word A m × U) s → ℝ) =
      G ∘ Fibre.fine := by
    funext x
    simp [masked,Update.Ring.keep,G]
  have hv : (V.card:ℝ) ≤ P.H :=
    (Nat.cast_le.mpr (card_le_card hV)).trans
      (hs.lower (by omega : 3*combine s m/4 ≤ combine s m)).volume
  rw [hg]
  refine group_cut hq J hh hk hd hD hf he hr (Nat.div_le_self _ _) hs hv id
    (fun v hv => energy_support le_rfl (hV hv)) ?_ ?_
  · intro x
    unfold limited
    rw [← sum_attach]
    exact sum_congr rfl fun i _ => Node.tick_mem _ _ (hV i.property)
  intro x
  unfold G
  rw [← sum_attach]
  refine sum_congr rfl fun i _ => ?_
  rw [cellValue,dite_eq_left (energy_support hr (hV i.property))]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Trim
end
