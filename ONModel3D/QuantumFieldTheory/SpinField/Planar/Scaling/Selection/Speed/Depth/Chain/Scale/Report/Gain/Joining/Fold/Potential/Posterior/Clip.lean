module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Envelope

/-! Record the local approximation of a formal test in its own smaller box, including multiplication by a bounded coarse factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

namespace Posterior

open MeasureTheory Filter Finset NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers posterior)
open Actual.Update.Dual (Priced reading reading_apply)
open Actual.Update.Ring (Step input span)
open Actual.Reverse (Row Test normAt lift)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Meet.Reading (Hilbert)
open Real (exp)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m d k n M N : ℕ} {K : Channel (width m) A} {p q : Letters A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η δ C D ρ : ℝ}

set_option maxHeartbeats 750000

open Meet.Green (discount discount_pos)

variable {X : Type} [NormedAddCommGroup X] {l : Filter ℕ} {R : ℕ → ℕ}
    {u v : ℕ → ℕ → Letters A} {U W : ℕ → X → ℕ → Rule A}

open Actual.Jet (Tame Panel curve)
open Actual.Update.Power (Pair extract)
open Actual.Ancestor.Marginal (energySeries energy_zero)
open Actual.Ancestor.Marginal.Grade (path quotient response_expansion convolution)
open Meet.Taylor (table kernel response)
open Recovery.Layer.Band.Tree (combine le_combine)
open Recovery.Letter (Word)
open WordJet (Direction)
open PowerSeries (C coeff)

open WordJet WordJet.Refine WordJet.Shield
open Update.Ring (moment_iff)
open Actual.Ancestor (BoundedJet)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)


def Clip (p : Letters A) (d k : ℕ) (D E : ℝ) (h : n ≤ N) (g : Word A N → Direction) :=
  ∃ f, Envelope p d k D f ∧ Envelope p d k E (g - crop h f)

variable {E B : ℝ} {g : Word A N → Direction} {h : n ≤ N}

theorem Clip.multiply (ht : Clip p d k D E h g)
    (hp : ∀ S x, 0 < entries p S x) (hk : 0 < k) {f : Test A n} (hf : ∀ x, |f x| ≤ 1) :
    Clip p d k D E h (fun x => g x * PowerSeries.C (lift h f x)) := by
  obtain ⟨G,hG,hΔ⟩ := ht
  refine ⟨_,hG.right hp hk hf,?_⟩
  have he : (fun x => g x * PowerSeries.C (lift h f x)) -
      crop h (fun x => G x * PowerSeries.C (f x)) =
      fun x => (g - crop h G) x * PowerSeries.C (lift h f x) := by
    funext x
    exact (sub_mul (g x) (crop h G x) (PowerSeries.C (lift h f x))).symm
  rw [he]
  exact hΔ.right hp hk (f := lift h f) fun x => hf _

theorem Clip.mono (ht : Clip p d k D E h g)
    (hD : D ≤ B) (hE : E ≤ C) : Clip p d k B C h g := by
  obtain ⟨G,hG,hΔ⟩ := ht
  exact ⟨G,hG.mono le_rfl le_rfl hD,hΔ.mono le_rfl le_rfl hE⟩

theorem Clip.jet (ht : Clip p d k D E h g)
    (hp : ∀ S x, 0 < entries p S x) (hk : 0 < k) :
    ∃ G, BoundedJet (table p hp (box n)) d k (((d:ℝ)+1)*D) G ∧
      BoundedJet (table p hp (box N)) d k (((d:ℝ)+1)*E) (g - crop h G) := by
  obtain ⟨G,hG,hΔ⟩ := ht
  exact ⟨G,hG.jet hp hk,hΔ.jet hp hk⟩

end Posterior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
