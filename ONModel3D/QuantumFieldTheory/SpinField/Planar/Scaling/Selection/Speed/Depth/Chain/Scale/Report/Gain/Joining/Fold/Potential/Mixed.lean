module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Field.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Split

/-! A mixed coefficient uses the background energy on every posterior leg and an independent direction in the central block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table)
open Actual.Update
open Actual.Update.Ring
open Real (exp)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N k d s : ℕ} {P : Precision} {δ D c C ρ : ℝ} {H V : Layers A}
    {q z : Letters A} {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K}
    {hq : ∀ S x, 0 < entries q S x} {hz : ∀ S x, 0 < entries z S x}

def mixed (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (s d : ℕ) (H V : Layers A) := vary hc hq s d (fun _ => H) (central m s V)

def Close (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x) (H V : Layers A) (d k s : ℕ) (ρ : ℝ) : Prop :=
  ∀ N (h : s ≤ N), N ≤ 2*s →
    Moment (table z hz (box N)) k (exp (-(ρ*s)))
      (fun x => mixed hc hq N d H V x - mixed hc hq s d H V (extract h x))

variable [Nonempty A]
    {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {R : Route A (Word A m)} {L : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U}

theorem mixed_close (a : Ready P m d k s δ D c C ρ)
    (t : Track A R L b G) (hR : R.kernel = Meet.Terminal.rule hc 0)
    (hh : Homogeneous q) (ht : K.push q = z)
    (hk : 0 < k) (hδ : 0 < δ) (hc' : 0 < c) (hC : 0 ≤ C)
    (hd : Display (blockTable q hq m) L b hz c C)
    (hf : Decays q (input d k) δ D H) (hv : Decays q (input d k) δ D V) :
    Close hc hq hz H V d k s ρ := by
  intro N h hN
  have hp := a.panel.lower (combine_mono m hN)
  have h₁ := a.shields hd hc' hC N
  have h₂ := a.shields hd hc' hC s
  have he : input d k = (P.reserve+1)*Fibre.order d k := by rw [input,a.exact]
  rw [he] at hf hv
  have hu : Actual.Update.Ring.start d s ≤ s := by
    have hu₀ := radius_le (Actual.Update.Ring.start d s) d
    have hu₁ := cover_start d s
    unfold cover at hu₁
    omega
  have hv' := cut_root hq L hh (Fibre.order_pos d hk) hδ a.large hv a.tail (hu.trans h) hp
  rw [root_project hu h] at hv'
  exact (Actual.Update.Ring.compare t hR hq hz hh ht hk hδ a.large hf a.tail h a.guard
    (cover_start _ _) hp a.budget h₁ h₂ hv'
    (cut_root hq L hh (Fibre.order_pos d hk) hδ a.large hv a.tail hu (hp.lower (combine_mono _ h)))
    (root_read P V hu)).mono a.error


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
