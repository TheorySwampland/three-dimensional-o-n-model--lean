module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Law

/-! Uniform comparison of finite posterior coefficients on nested
panels, for two tests admitting the same bounded inner approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table kernel)
open Real (exp)
open scoped Classical

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m N r k d s : ℕ} {P : Precision} {δ D : ℝ} {H : Layers A}
    {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {R : Route A (Word A m)} {L : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U}
    (t : Track A R L b G) (hR : R.kernel = Meet.Terminal.rule hc 0)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)

include t hR in
theorem read_fibre (H : Layers A) (d : ℕ) (F : Word A (combine N m) → ℝ)
    (x : Word (Word A m × U) N) :
    Fibre.response (record hq L N) (terminal (b ∘ Prod.snd)) d
      (energy H (combine N m) ∘ Fibre.fine) (F ∘ Fibre.fine) x =
        vary hc hq N d (fun _ => H) F (lastWord b x) := by
  change Fibre.response (record hq L N) (lastWord b) _ _ _ _ = _
  unfold record
  rw [Fibre.transport (Fibre.read t hR hq x),vary,Meet.Coefficient.backward_apply]

include t hR in
theorem compare (hh : Homogeneous q) (ht : K.push q = z)
    (hk : 0 < k) (hd : 0 < δ) (hD : D ≤ P.H)
    (hf : Decays q ((P.reserve+1)*Fibre.order d k) δ D H)
    (he : exp (-(δ*r)) ≤ P.E)
    (h : s ≤ N) (hr : 16 ≤ r) (hs : cover d r ≤ s)
    (hN : Within P (combine N m)) (hc₀ : Fibre.Budget P d)
    (h₁ : Shields P (b ∘ Prod.snd) (record hq L N) d k r)
    (h₂ : Shields P (b ∘ Prod.snd) (record hq L s) d k r)
    {F : Word A (combine N m) → ℝ} {F' : Word A (combine s m) → ℝ}
    {g : Word (Word A m × U) s → ℝ}
    (hF : Fibre.Cut P (record hq L N) (Fibre.order d k) (F ∘ Fibre.fine) (g ∘ extract h))
    (hF' : Fibre.Cut P (record hq L s) (Fibre.order d k) (F' ∘ Fibre.fine) g)
    (hg : ReadsOn (fun i : ↥(box s) => i.val ∈ box r) g) :
    Moment (table z hz (box N)) k (P.err (Fibre.exponent d+5))
      (fun x => vary hc hq N d (fun _ => H) F x -
        vary hc hq s d (fun _ => H) F' (extract h x)) := by
  have h₀ := radius_le r d
  unfold cover at hs
  have h₃ := le_combine s m
  have h₄ := le_combine N m
  have hF₀ := cut_panel hq L hh (Fibre.order_pos d hk) hd hD hf he
    (by omega : r ≤ combine N m/16) hN d
  have hG₀ := cut_panel hq L hh (Fibre.order_pos d hk) hd hD hf he
    (by omega : r ≤ combine s m/16) (hN.lower (combine_mono _ h)) d
  have hu := hc₀.compare hk (restriction hq L hh h) (terminal_sees (b ∘ Prod.snd) h)
    (degree P H r m N d U) (degree P H r m s d U) hF₀ hG₀ hF hF'
    (split_ring H h hr hs hN h₁ h₂ hg)
  have hi := t.image (blockTable q hq m N)
  rw [block_output hR hq hz ht] at hi
  rw [← hi.moment]
  refine hu.dom fun x => le_of_eq (congrArg abs ?_)
  rw [read_fibre t hR hq,read_fibre t hR hq]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring
end
