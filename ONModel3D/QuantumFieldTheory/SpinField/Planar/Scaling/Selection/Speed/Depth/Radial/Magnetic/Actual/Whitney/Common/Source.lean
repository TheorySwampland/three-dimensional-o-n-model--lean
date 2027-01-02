module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Outer
import Mathlib.Tactic.Positivity

/-! State the actual posterior expansion on bounded inner observations. The inner law is fixed while the larger posterior sees every outer output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common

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

open Nest (law total response)
open Update.Clip (order reach)
open WordJet (read)

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p p' q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {hp' : ∀ S x, 0 < entries p' S x} {hz : ∀ S x, 0 < entries z S x}
    {ε C y : ℝ} {I : ℕ} {h : s ≤ N}

def Source (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
    (h : s ≤ N) (H : Layers A) (d I : ℕ) (ε : ℝ) : Prop :=
  ∀ X : Word A (combine s m) → ℝ, (∀ x, |X x| ≤ 1) →
    Moment (table z hz (box N)) I (ε^d) (fun x =>
      (Nest.law hc hp N x).mean (X ∘ extract (combine_mono m h)) -
      WordJet.read d (Meet.Taylor.response (Nest.law hc hq N x) (energy H (combine N m))
        (X ∘ extract (combine_mono m h))))

omit [Nonempty A] in
theorem mean (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x) (ht : K.push q = z)
    (N : ℕ) (F : Word A (combine N m) → ℝ) :
    (table z hz (box N)).mean (fun x => (Nest.law hc hq N x).mean F) =
      (table q hq (box (combine N m))).mean F := by
  have he := (table q hq (box (combine N m))).posterior_average
    (kernel (Meet.Terminal.support hc N)) F
  rw [Meet.Taylor.push_mean,ht] at he
  exact he

omit [Nonempty A] in
theorem Source.apply (hs : Source hc hp hq hz h H d I ε)
    (tilt : Finite.Tilt d k I C) (ht : K.push q = z)
    (hε : 0 < ε) (hu : ε ≤ 1)
    (hH : Moment (table q hq (box (combine N m))) I ε (energy H (combine N m)))
    {B G : Word A (combine s m) → ℝ} (hB : ∀ x, |B x| ≤ ε) (hG : ∀ x, |G x| ≤ 1) :
    Moment (table z hz (box N)) k (C*ε^d)
      (fun x => WordJet.read d (Meet.Taylor.response (Nest.law hc hp N x)
        (B ∘ extract (combine_mono m h)) (G ∘ extract (combine_mono m h))) -
        WordJet.read d (Meet.Taylor.response (Nest.law hc hq N x)
          (energy H (combine N m) + B ∘ extract (combine_mono m h))
          (G ∘ extract (combine_mono m h)))) := by
  refine tilt _ _ _ _ _ _ _ hε hu (fun x => hB _) (fun x => hG _) ?_ ?_
  · rw [mean hc hq hz ht]
    exact hH.bound
  intro i _ g hg
  have hall {f : Word A (combine s m) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
      ∀ x, |(B^i*f) x| ≤ 1 :=
    fun x => (Finite.potential hB hf i x).trans (pow_le_one₀ hε.le hu)
  rcases hg with rfl|rfl
  · have he : (B ∘ extract (combine_mono m h))^i * (G ∘ extract (combine_mono m h)) =
        (B^i*G) ∘ extract (combine_mono m h) := by
      funext x
      simp only [Function.comp_apply,Pi.mul_apply,Pi.pow_apply]
    rw [he]
    exact hs (B^i*G) (hall hG)
  have he : (B ∘ extract (combine_mono m h))^i * 1 =
      (B^i*1) ∘ extract (combine_mono m h) := by
    funext x
    simp only [Function.comp_apply,Pi.mul_apply,Pi.pow_apply,Pi.one_apply]
  rw [he]
  exact hs (B^i*1) (hall (by simp))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common
end
