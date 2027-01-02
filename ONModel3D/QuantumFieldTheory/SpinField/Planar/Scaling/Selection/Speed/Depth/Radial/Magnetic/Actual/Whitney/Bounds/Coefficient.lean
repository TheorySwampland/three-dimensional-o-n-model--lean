module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Bound

/-! Transfer perturbations of the energy and test through a finite posterior coefficient using the actual grouped input law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds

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
    {p q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {hz : ∀ S x, 0 < entries z S x} {ε C y : ℝ}

open Update.Clip (order)
open Actual.Update.Fibre (loss)

theorem coefficient (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x) (ht : K.push q = z)
    (hk : 0 < k) (hε : 0 ≤ ε)
    {A₀ B F G : Word A (combine N m) → ℝ}
    (ha : Moment (table q hq (box (combine N m))) (Update.Fibre.order d k) 1 A₀)
    (hb : Moment (table q hq (box (combine N m))) (Update.Fibre.order d k) 1 B)
    (hg : Moment (table q hq (box (combine N m))) (Update.Fibre.order d k) 1 G)
    (hd : Moment (table q hq (box (combine N m))) (Update.Fibre.order d k) ε (A₀-B))
    (he : Moment (table q hq (box (combine N m))) (Update.Fibre.order d k) ε (F-G)) :
    Moment (table z hz (box N)) k (loss d*4^d*ε)
      (fun x => PowerSeries.coeff d (Meet.Taylor.response (Nest.law hc hq N x) A₀ F) -
        PowerSeries.coeff d (Meet.Taylor.response (Nest.law hc hq N x) B G)) := by
  let r := Route.last (Meet.Terminal.rule hc 0)
  obtain ⟨U,_,_,_,_,J,b,G₀,t⟩ := tracked r
  have hr : r.kernel = Meet.Terminal.rule hc 0 := rfl
  have hi := t.image (blockTable q hq m N)
  rw [block_output hr hq hz ht] at hi
  rw [← hi.moment]
  have h := marginal hq J N
  rw [fibre_order] at ha hb hg hd he
  have hu := Update.Fibre.change_bound (terminal (b ∘ Prod.snd)) (n := d) hk hε
    ((h.moment A₀).mpr ha) ((h.moment B).mpr hb) ((h.moment G).mpr hg)
    ((h.moment (A₀-B)).mpr (show Moment _ _ (ε*1) _ from by simpa only [mul_one] using hd))
    (f := F ∘ Update.Fibre.fine)
    ((h.moment (F-G)).mpr (show Moment _ _ (ε*1) _ from by simpa only [mul_one] using he))
  rw [one_pow,mul_one,mul_one,← mul_assoc] at hu
  refine hu.dom fun x => le_of_eq (congrArg abs ?_)
  exact congrArg₂ (· - ·) (Update.Fibre.transport (Update.Fibre.read t hr hq x) A₀ F d).symm
    (Update.Fibre.transport (Update.Fibre.read t hr hq x) B G d).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds
end
