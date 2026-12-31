module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Tape
import Mathlib.Tactic.Positivity

/-! The fine observable is replaced before conditioning. Its error is propagated only in the true channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport

open Finset MeasureTheory Reference
open Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Tier (lo Slim)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {V W : Hilbert p} {n r k : ℕ} {Y d D B ε δ : ℝ}

open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine group)
open Meet.Terminal (rule)

variable [Nonempty A] {m : ℕ} {K J : Channel (width m) A} {p' q' : Letters A}
    {hc : Meet.Mixing.Interior K} {hc' : Meet.Mixing.Interior J} {f : Word A n → ℝ}
    {hp' : ∀ S x, 0 < entries p' S x} {hq' : ∀ S x, 0 < entries q' S x}
    {hh : Homogeneous p} {h : Homogeneous q} {ht : K.push p = p'} {hu : J.push q = q'}

theorem advance_bound (hc : Meet.Mixing.Interior K) (hh : Homogeneous p)
    (hp : ∀ S x, 0 < entries p S x) (hp' : ∀ S x, 0 < entries p' S x)
    (ht : K.push p = p') (hn : n ≤ r) (hf : ∀ x, |f x| ≤ B) (y : Word A r) :
    |reading hp' r (Carrier.advance hh hp ht ((Hilbert.tests p).expand (box n) f)) y| ≤
      (box m).card*B := by
  rw [bundle_prediction hc hh hp hp' ht hn]
  exact Law.abs_mean_bound _ (bundle_bound m hn hf)

theorem Near.advance_prediction
    (a : Near (tape (blockTable p hp m r) (rule hc 0))
      (tape (blockTable q hq m r) (rule hc' 0)) (ε^k))
    (hh : Homogeneous p) (h : Homogeneous q)
    (hp' : ∀ S x, 0 < entries p' S x) (hq' : ∀ S x, 0 < entries q' S x)
    (ht : K.push p = p') (hu : J.push q = q') (hk : 0 < k)
    (he : 0 ≤ ε) (hB : 0 ≤ B) (hn : n ≤ r) (hf : ∀ x, |f x| ≤ B)
    (hv : NormLE p k D (V - (Hilbert.tests p).expand (box n) f)) :
    Moment (table p' hp' (box r)) k (2*((box m).card*D+2*((box m).card*B)*ε))
      (fun y => reading hp' r (Carrier.advance hh hp ht V) y -
        reading hq' r (Carrier.advance h hq hu ((Hilbert.tests q).expand (box n) f)) y) := by
  have h₀ := hv.propagate hh hp ht hk
  rw [map_sub] at h₀
  have h₁ := reading_diff hp' r hk h₀
  have h₂ := a.batch_prediction hk he (by positivity) (bundle_bound m hn hf)
  rw [output_table hc hp hp' ht] at h₂
  simp only [bundle_prediction hc hh hp hp' ht hn] at h₁
  simp only [bundle_prediction hc' h hq hq' hu hn]
  simpa only [sub_add_sub_cancel] using h₁.add h₂ hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end
