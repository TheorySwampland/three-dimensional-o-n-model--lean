module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Gradient.Oscillation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Gradient.Contraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Reading
import Mathlib.Tactic.Linarith

/-! Bound a one-site derivative of the exact finite log likelihood minus the prescribed field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Seed

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (positive project fiber Hilbert)
open Recovery.Letter (Word)
open Meet.Restart
open Reflect (windowField)
open Reflect.Trial (Admissible payment)
open Real (exp log)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {f : ∀ t, Word A t → ℝ} {i : Site}
    {L M m n R N r k C₀ L₀ : ℕ} {c d D K κ η : ℝ}

open Meet.Reading (Tests)

theorem outside (p : Letters A) (F : Word A R → ℝ) (hi : i ∈ box r) :
    Layer.difference p i ((Hilbert.tests p).expand (box R) (centred p r F)) =
      Layer.difference p i ((Hilbert.tests p).expand (box R) F) := by
  let W := box R \ box r
  let G := border p (box R) (box r) F
  have he : (Hilbert.tests p).expand (box R) (centred p r F) =
      (Hilbert.tests p).expand (box R) F - (Hilbert.tests p).expand W G := by
    rw [(Hilbert.tests p).expand_refine (show W ⊆ box R from sdiff_subset),
      Tests.expand_sub]
    rfl
  have hout : i ∉ W := fun h => (mem_sdiff.mp h).2 hi
  have hg : Layer.difference p i ((Hilbert.tests p).expand W G) = 0 :=
    sub_eq_zero.mpr (LocalTest.condition_expand hout G).symm
  rw [he,map_sub,hg,sub_zero]

variable [Nonempty A]

def field (p : Letters A) (f : ∀ t, Word A t → ℝ) (L n R : ℕ) : Hilbert p :=
  (Hilbert.tests p).expand (box R) (windowField f (3*L) n)

theorem derivative_eq (p : Letters A) (f : ∀ t, Word A t → ℝ) (hi : i ∈ box r) :
    Layer.difference p i ((Hilbert.tests p).expand (box R) (centred p r (residue p f L n))) =
    Layer.difference p i (whole p R) - Layer.difference p i (field p f L n R) := by
  rw [outside p _ hi,← map_sub,whole,field,Tests.expand_sub]
  rfl

theorem derivative_bound (hp : ∀ V x, 0 < entries p V x) (hh : Homogeneous p)
    (hr : n+m ≤ R) (h : Trial.Strong p f L m r n R η) (hi : i ∈ box r) :
    lpNorm (Layer.difference p i (whole p R) - Layer.difference p i (field p f L n R) :
      Hilbert p) 1 p.toMeasure ≤ 4*η := by
  rw [← derivative_eq p f hi]
  refine (difference_first hp i _).trans ?_
  have ht := word_moment hp (box R) (centred p r (residue p f L n)) (by decide : 0 < 1)
  simp only [pow_one,Nat.cast_one] at ht
  rw [← ht]
  have he : (Meet.Taylor.table p hp (box R)).mean
      (fun x => |centred p r (residue p f L n) x|) ≤ 2*η := oscillation hp hh hr h
  linarith only [he]

end Seed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
