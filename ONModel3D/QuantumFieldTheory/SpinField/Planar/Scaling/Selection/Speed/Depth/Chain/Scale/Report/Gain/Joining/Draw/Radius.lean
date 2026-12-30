module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Parent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Prefix

/-! Geometric inequalities for a single transition. The fine and
coarse localization radii need not coincide. On either scale
the local score reads only cells in the stated support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Trial (Joint)
open scoped Classical
open Critical (mem_box_norm)
open Critical.Cut (box_subset)
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Band
open Recovery.Layer.Band.Tree (combine)
open Reflect (slice partialField windowField)

structure Fits (m l H d L' L a' a R' R : ℕ) : Prop where
  wide : 10*a ≤ R
  path : d+H*l+l ≤ a
  read : 3*L ≤ a
  short : l ≤ d
  block : 3*L' ≤ d*width m
  fine : a' ≤ d*width m
  pad : combine (3*R) m + 3*L' ≤ combine (3*R+2*L) m
  nested : combine (3*R+2*L) m ≤ 3*R'+2*L'
  outer : combine (3*R) m ≤ 2*R'

variable {Ω Θ U V C E : Type} {s m R R' p l L L' n : ℕ}
    {W : Tape Ω Θ U V C E s m R} {t : Θ}
variable {H a d : ℕ} {f : Task s R → ℕ} {r : Sequence s R n}
    {i : Site} {x z : Ω} {e : Task s R}
variable {a' : ℕ}

theorem Fits.interior (h : Fits m l H d L' L a' a R' R) :
    box (3*R+2*L) ⊆ box (8*R) := by
  have hr := h.read
  have hw := h.wide
  exact box_subset (by omega)

theorem Fits.cover (h : Fits m l H d L' L a' a R' R) (hi : i ∈ box (3*R+2*L)) :
    Trace.window d i ⊆ box (8*R) := by
  have hr := h.read
  have hw := h.wide
  have hp := h.path
  exact fun _ hj => reach hj hi (by omega)

namespace Tape

variable [Fintype Ω] [Fintype Θ] {J : Joint Ω Θ U V R' R}

theorem fee_eq (k : Cell R) (he : ∀ j : Cell R, j.val ∈ Trace.window l k.val →
    W.cell j x = W.cell j z) : W.fee J p l t k x = W.fee J p l t k z := by
  have hx := he k (Trace.window_self _ _)
  refine congrArg₂ (· - ·) (congrArg W.logK hx) (sum_congr rfl fun j _ => congrArg Real.log ?_)
  have hk : W.key p l t (j,k) x = W.key p l t (j,k) z :=
    key_eq.mpr fun u hu => known_of_cell (he u hu)
  have hv : W.value (j,k) x = W.value (j,k) z := congrArg (W.grade j) hx
  rw [rate,rate,hk,hv]

variable [Nonempty U] [MeasurableSpace U] [MeasurableSpace V] {u : Letters U} {v : Letters V}
    {F : ∀ k, Word U k → ℝ} {κ D : ℝ}

theorem Presents.localA (hw : W.Presents J u v F p l L' L κ D) (h : Fits m l H d L' L a' a R' R)
    (hi : i ∈ box (3*R+2*L))
    (he : ∀ k : Cell R, k.val ∈ Trace.window d i → W.cell k x = W.cell k z) :
    J.A t i x = J.A t i z := by
  let k : Cell R := ⟨i,h.interior hi⟩
  change J.A t k.val x = J.A t k.val z
  rw [hw.reading t k hi,hw.reading t k hi]
  exact congrArg₂ (· + ·) (hw.block_local h.block (h.cover hi) he)
    (fee_eq _ fun u hu => he u (wider hu h.short))

end Tape

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
