module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Shift.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Kernel

/-! The last word of the translated physical record gives the true posterior response in the large box and the crop of the response in the small box. -/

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
open Meet.Taylor (kernel)
open PowerSeries (coeff)
variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {T : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U}
    (t : Track A T J b G) (ht : T.kernel = Meet.Terminal.rule hc 0)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)

def moved (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (d : ℕ) (H V : Layers A) (hfine : τ (width m • u) (box (combine s m)) ⊆ box (combine N m)) :=
  vary hc hq N d (fun _ => H) (central m s V ∘ crop hfine)

include t ht in
theorem last (H V : Layers A) (d : ℕ)
    (hfine : τ (width m • u) (box (combine s m)) ⊆ box (combine N m))
    (x : Word (Word A m × U) N) :
    moved hc hq d H V hfine (lastWord b x) =
      Fibre.response (record hq J N) (lastWord b) d
        (energy H (combine N m) ∘ Fibre.fine)
        ((central m s V ∘ crop hfine) ∘ Fibre.fine) x := by
  unfold record
  rw [Fibre.transport (Fibre.read t ht hq x)]
  exact Meet.Coefficient.backward_apply _ _ _ _ _ _

include t ht in
theorem localized {e : Equiv.Perm ↥(box N)} (he : Fits u s e)
    (hh : Homogeneous q) (hp : K.push q = z)
    (hk : 0 < k) (hd : 0 < δ) (hD : D ≤ P.H)
    (hf : Decays q ((P.reserve+1)*Fibre.order d k) δ D H)
    (hv : Decays q ((P.reserve+1)*Fibre.order d k) δ D V)
    (hδ : exp (-(δ*r)) ≤ P.E)
    (h : τ u (box s) ⊆ box N) (hs : s ≤ N) (hr : 16 ≤ r) (h₀ : cover d r ≤ s)
    (hN : Within P (combine N m)) (ha : Fibre.Budget P d)
    (h₁ : Shields P (b ∘ Prod.snd) (image (record hq J N) e) d k r)
    (h₂ : Shields P (b ∘ Prod.snd) (record hq J s) d k r)
    (hu : u ∈ box (N/2)) (h8 : 8*s ≤ N) (h4 : 4 ≤ N)
    (hfine : τ (width m • u) (box (combine s m)) ⊆ box (combine N m)) :
    Moment (table z hz (box N)) k (P.err (Fibre.exponent d+5))
      (fun x => moved hc hq d H V hfine x -
        Fold.Potential.mixed hc hq s d H V (crop h x)) := by
  have hm := record_compare hq he hh hk hd hD hf hv hδ h hs hr h₀ hN ha h₁ h₂ hu h8 h4 hfine
  have hi := t.image (blockTable q hq m N)
  rw [block_output ht hq hz hp] at hi
  rw [← hi.moment]
  refine hm.dom fun x => ?_
  rw [last t ht hq,show crop h (lastWord b x) = lastWord b (crop h x) from rfl,
    Fold.Potential.Cell.mixed_eq]
  unfold record
  rw [Fibre.transport (Fibre.read t ht hq (crop h x))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Shift
end
