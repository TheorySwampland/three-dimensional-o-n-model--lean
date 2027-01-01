module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Linear

/-! The same-degree coefficient contracts the two moments simultaneously,
using the one-step spatial error only on the local representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial

open Finset Reference Real
open Reverse (Test normAt lift normAt_mono normAt_lift normAt_nonneg)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {n m N r R k j a P : ℕ} {p q : Letters A}
    {B C D E H c : ℝ} {f g : Test A N}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open WordJet PowerSeries
open Meet.Reading (positive)
open Update.Power (Pair)
open Marginal.Grade (mean quotient)
open Meet.Taylor (table kernel)
open Recovery.Layer.Band.Tree (combine le_combine)
open UniqueCFT.Report (Law)

variable {s : ℕ} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)

variable {κ : ℝ} {q : ℕ → Letters A} (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)

theorem predicted (i : ℕ) (y : ℕ → Pair A s) (hn : n ≤ N) (f : Test A n) :
    coefficient hc (positive (hq i) hκ) y 0 n N ⟨hn⟩ f =
      Reverse.predict hc hκ hq N i (lift hn f) := by
  have h := respects hc (positive (hq i) hκ) y 0 hn (lift hn f) f
  rw [sub_self,initial hc hκ hq,initial hc hκ hq,map_zero] at h
  exact (sub_eq_zero.mp h.symm).symm

theorem diagonal (i : ℕ) (y : ℕ → Pair A s) (hn : n ≤ N)
    (hr : 0 < r) (hq' : K.push (q i) = q (i+1))
    (ht : ∀ f : Test A n, normAt (q (i+1)) r
      (Reverse.predict hc hκ hq N i (lift hn f) - lift hn (Reverse.predict hc hκ hq n i f))
        ≤ C * normAt (q i) (2*r) f) :
    Move (coefficient hc (positive (hq i) hκ) y 0) (q i) (q (i+1)) (le_refl n) hn
      (2*r) r (2*r) r 1 C := by
  refine ⟨respects hc _ y _ hn,?_,?_,?_⟩
  · intro f
    rw [initial hc hκ hq,one_mul]
    exact Reverse.predict_contract hc hκ hq (by omega) hq' f
  · intro f
    rw [initial hc hκ hq,one_mul]
    exact Reverse.predict_contract hc hκ hq hr hq' f
  intro f
  rw [Word.Fold.Potential.Posterior.restrict,initial hc hκ hq,predicted hc hκ hq]
  exact ht f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial
end
