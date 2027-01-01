module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Trim.Sprout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Trim.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Slide.Split


/-! Apply the finite difference comparison to all the selected tests. The returned moment is taken on the actual unrelabelled record. -/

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

open Slide (image turn Fits port)
open Node (sprout active)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype U]
    {q : Letters A} (hq : ∀ S x, 0 < entries q S x) {J : Word A m → Law U} {b : U → A}

set_option maxHeartbeats 900000 in
theorem compare {e : Equiv.Perm ↥(box N)} (he : Fits u s e)
    (hh : Homogeneous q) (hk : 0 < k) (hd : 0 < δ) (hD : D ≤ P.H)
    (hf : Decays q ((P.reserve+1)*Fibre.order d k) δ D H)
    (hδ : exp (-(δ*r)) ≤ P.E)
    (h : τ u (box s) ⊆ box N) (hs : s ≤ N) (hr : 16 ≤ r) (h₀ : cover d r ≤ s)
    (hN : Within P (combine N m)) (ha : Fibre.Budget P d)
    (h₁ : Shields P (b ∘ Prod.snd) (image (record hq J N) e) d k r)
    (h₂ : Shields P (b ∘ Prod.snd) (record hq J s) d k r) :
    Moment (record hq J N) k (P.err (Fibre.exponent d+5))
      (fun x => Fibre.response (record hq J N) (lastWord b) d
        (energy H (combine N m) ∘ Fibre.fine) (sprout m N u H ∘ Fibre.fine) x -
        Fibre.response (record hq J s) (lastWord b) d
          (limited (port m N s u) H (combine s m) ∘ Fibre.fine)
          (stem (active m N u) H s ∘ Fibre.fine) (crop h x)) := by
  have hs' : Within P (combine s m) := hN.lower (combine_mono _ hs)
  have h₃ : 16*r ≤ s := (Nat.mul_le_mul_left 16 (radius_le r d)).trans h₀
  have h₄ := le_combine s m
  have h₅ := le_combine N m
  have hk' := Fibre.order_pos d hk
  have hi := Slide.image_back (record hq J N) e
  have hA := pull hi (cut_panel hq J hh hk' hd hD hf hδ
    (by omega : r ≤ combine N m/16) hN d)
  have hB := limited_cut hq J hh hk' hd hD hf hδ (by omega : r ≤ combine s m/16)
    hs' (V := port m N s u) (filter_subset _ _) d
  have hF := pull hi (sprout_cut hq J hh hk' hd hD hf hδ h (by omega)
    (by omega : r ≤ combine N m/16) hN)
  have hG := stem_cut hq J hh hk' hd hD hf hδ (by omega : r ≤ s) hs' (active m N u)
  have hx : (bud (active m N u) P H (by omega : r ≤ s) ∘ crop h) ∘
      (turn (Word A m × U) e).symm = bud (active m N u) P H (by omega : r ≤ s) ∘ extract hs :=
    funext fun x => congrArg (bud _ _ _ _) (he.crop_eq h hs x)
  rw [hx] at hF
  rw [← Translate.sheet_empty (N := N) (m := m) (U := U) u P H r d] at hA
  have hm := ha.compare hk (he.restrict hs (history_crop hq hh h J))
    (terminal_sees (b ∘ Prod.snd) hs)
    ((Translate.sheet_degree u P H r m N d U).map
      (fun f => f ∘ (turn _ e).symm) (fun _ _ => rfl))
    (Slide.degree P H r m s d U (port m N s u)) hA hB hF hG
    (he.split H h hs hr h₀ hN h₁ h₂ (bud_read _ _ _ _))
  rw [← hi.moment]
  refine hm.dom fun x => le_of_eq (congrArg abs ?_)
  rw [Slide.response_turn,he.crop_eq h hs]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Trim
end
