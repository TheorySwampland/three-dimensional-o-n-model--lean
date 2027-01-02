module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Trim.Window

/-! In the large record evaluate the whole translated test block from the smaller box. Its clipped version comes from pulling back the very same small-record cut. Only the background energy needs two separate cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Shift

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract group le_combine child)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics (mem_move)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update
open Actual.Update.Ring
open Actual.Ancestor.Marginal
open Meet.Taylor (table)
open Real (exp)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A U : Type} {m N n s r d k : ℕ} {u : Site}
    {P : Precision} {H V : Layers A} {δ D : ℝ}
open Actual.Ancestor.Marginal.Slide (image turn Fits port)
open Actual.Ancestor.Marginal.Trim (pull stem_cut limited_cut stem bud bud_read limited limited_full)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype U]
    {q : Letters A} (hq : ∀ S x, 0 < entries q S x) {J : Word A m → Law U} {b : U → A}

theorem full_port (m : ℕ) (hu : u ∈ box (N/2)) (hs : 8*s ≤ N) (hN : 4 ≤ N) :
    port m N s u = full m s := by
  refine filter_true_of_mem fun v hv => (Node.inner_move m hu hs hN)
    ((mem_move _ v).mpr (box_subset (by omega : 3*combine s m/4 ≤ combine s m) hv))

set_option maxHeartbeats 950000 in
theorem record_compare {e : Equiv.Perm ↥(box N)} (he : Fits u s e)
    (hh : Homogeneous q) (hk : 0 < k) (hd : 0 < δ) (hD : D ≤ P.H)
    (hf : Decays q ((P.reserve+1)*Fibre.order d k) δ D H)
    (hv : Decays q ((P.reserve+1)*Fibre.order d k) δ D V)
    (hδ : exp (-(δ*r)) ≤ P.E)
    (h : τ u (box s) ⊆ box N) (hs : s ≤ N) (hr : 16 ≤ r) (h₀ : cover d r ≤ s)
    (hN : Within P (combine N m)) (ha : Fibre.Budget P d)
    (h₁ : Shields P (b ∘ Prod.snd) (image (record hq J N) e) d k r)
    (h₂ : Shields P (b ∘ Prod.snd) (record hq J s) d k r)
    (hu : u ∈ box (N/2)) (h8 : 8*s ≤ N) (h4 : 4 ≤ N)
    (hfine : τ (width m • u) (box (combine s m)) ⊆ box (combine N m)) :
    Moment (record hq J N) k (P.err (Fibre.exponent d+5))
      (fun x => Fibre.response (record hq J N) (lastWord b) d
        (energy H (combine N m) ∘ Fibre.fine)
        ((central m s V ∘ crop hfine) ∘ Fibre.fine) x -
        Fibre.response (record hq J s) (lastWord b) d
          (energy H (combine s m) ∘ Fibre.fine)
          (central m s V ∘ Fibre.fine) (crop h x)) := by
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
  have hG := stem_cut hq J hh hk' hd hD hv hδ (by omega : r ≤ s) hs' (univ : Finset ↥(box m))
  have hi' := he.restrict hs (history_crop hq hh h J)
  have hF := pull hi' hG
  have hx : (central m s V ∘ Fibre.fine) ∘ extract hs =
      (((central m s V ∘ crop hfine) ∘ Fibre.fine) ∘ (turn (Word A m × U) e).symm) := by
    funext x
    rw [Function.comp_apply,← he.crop_eq h hs]
    exact congrArg (central m s V) (Translate.fine_crop h _)
  rw [Trim.stem_full] at hG hF
  rw [hx] at hF
  rw [← Translate.sheet_empty (N := N) (m := m) (U := U) u P H r d] at hA
  have hm := ha.compare hk hi' (terminal_sees (b ∘ Prod.snd) hs)
    ((Translate.sheet_degree u P H r m N d U).map
      (fun f => f ∘ (turn _ e).symm) (fun _ _ => rfl))
    (Slide.degree P H r m s d U (port m N s u)) hA hB hF hG
    (he.split H h hs hr h₀ hN h₁ h₂ (bud_read _ _ _ _))
  rw [full_port m hu h8 h4,limited_full] at hm
  rw [← hi.moment]
  refine hm.dom fun x => le_of_eq (congrArg abs ?_)
  rw [Slide.response_turn,he.crop_eq h hs]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Shift
end
