module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest.Cut

/-! Compare a single response coefficient on the nested panels with the response of the combined inner tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest

open Filter Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table kernel)
open Meet.Reading.Orbit.Insertion (Degree)
open Critical.Cut (box_subset)
open Actual.Update (Layers)
open Actual.Update.Ring
open Real (exp)
open scoped Classical

variable {A U Z : Type} {m N r k d s n : ℕ} {P : Precision} {δ D : ℝ}
    {H V W : Layers A}

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {R : Route A (Word A m)} {L : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U}
    (t : Track A R L b G) (hR : R.kernel = Meet.Terminal.rule hc 0)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)

def law (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (N : ℕ) (x : Word A N) :=
  (table q hq (box (combine N m))).posterior (kernel (Meet.Terminal.support hc N)) x

def response (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (h : s ≤ N) (H V : Layers A) (F : Word A (combine s m) → ℝ) (x : Word A N) :=
  Meet.Taylor.response (law hc hq N x) (total h H V m) (F ∘ extract (combine_mono m h))

include t hR in
theorem read_fibre (h : s ≤ N) (H V : Layers A) (d : ℕ) (F : Word A (combine s m) → ℝ)
    (x : Word (Word A m × U) N) :
    Update.Fibre.response (record hq L N) (terminal (b ∘ Prod.snd)) d
      (total h H V m ∘ Update.Fibre.fine) ((F ∘ extract (combine_mono m h)) ∘ Update.Fibre.fine) x =
        PowerSeries.coeff d (response hc hq h H V F (lastWord b x)) :=
  Update.Fibre.transport (Update.Fibre.read t hR hq x) _ _ _

include t hR in
theorem compare (hh : Homogeneous q) (ht : K.push q = z)
    (hk : 0 < k) (hd : 0 < δ) (hD : D ≤ P.H)
    (hf : Decays q ((P.reserve+1)*Update.Fibre.order d k) δ D H)
    (hv : Decays q ((P.reserve+1)*Update.Fibre.order d k) δ D V)
    (he : exp (-(δ*r)) ≤ P.E)
    (h : s ≤ N) (hr : 16 ≤ r) (hs : cover d r ≤ s)
    (hN : Within P (combine N m)) (hc₀ : Update.Fibre.Budget P d)
    (h₁ : Shields P (b ∘ Prod.snd) (record hq L N) d k r)
    (h₂ : Shields P (b ∘ Prod.snd) (record hq L s) d k r)
    {F : Word A (combine s m) → ℝ} {g : Word (Word A m × U) s → ℝ}
    (hF : Update.Fibre.Cut P (record hq L s) (Update.Fibre.order d k) (F ∘ Update.Fibre.fine) g)
    (hg : ReadsOn (fun i : ↥(box s) => i.val ∈ box r) g) :
    Moment (table z hz (box N)) k (P.err (Update.Fibre.exponent d+5))
      (fun x => PowerSeries.coeff d (response hc hq h H V F x) -
        Update.vary hc hq s d (fun _ => H + V) F (extract h x)) := by
  have h₀ := radius_le r d
  unfold cover at hs
  have h₃ := le_combine s m
  have hr' : r ≤ combine s m/16 := by omega
  have hF₀ := cut hq L hh (Update.Fibre.order_pos d hk) hd hD hf hv he h hr' hN d
  have hG₀ := cut hq L hh (Update.Fibre.order_pos d hk) hd hD hf hv he (le_refl s) hr'
    (hN.lower (combine_mono _ h)) d
  have hF' : Update.Fibre.Cut P (record hq L N) (Update.Fibre.order d k)
      ((F ∘ extract (combine_mono m h)) ∘ Update.Fibre.fine) (g ∘ extract h) :=
    ⟨fun x => hF.uniform (extract h x),((restriction hq L hh h).moment _).mpr hF.error⟩
  have hu := hc₀.compare hk (restriction hq L hh h) (terminal_sees (b ∘ Prod.snd) h)
    (mask_degree P H V r h d m U) (mask_degree P H V r (le_refl s) d m U)
    hF₀ hG₀ hF' hF (separate H V h hr hs hN h₁ h₂ hg)
  have hi := t.image (blockTable q hq m N)
  rw [block_output hR hq hz ht] at hi
  rw [← hi.moment]
  refine hu.dom fun x => le_of_eq (congrArg abs ?_)
  rw [read_fibre t hR hq,total_self,Update.Ring.read_fibre t hR hq]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest
end
