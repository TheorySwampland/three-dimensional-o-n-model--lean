module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Operation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Path

/-! The physical coefficient for a fixed local test is a finite sum of tame diagonal responses. -/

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


variable {s : ℕ} (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (y : ℕ → Pair A s)

def coefficient (d : ℕ) : Rule A :=
  ∑ j ∈ range (d+1), extract (d^2) d fun t => rule hc hp (curve y d t).1 j

def projection (h : n ≤ N) (g : Word A n → Direction) (z : Word A N) : Direction :=
  quotient ((table p hp (box (combine N m))).posterior (kernel (Meet.Terminal.support hc N)) z)
    (energySeries (fun j => (y j).1) (combine N m))
    (fun x => g (Recovery.Layer.Band.Tree.extract (h.trans (le_combine N m)) x))

theorem real (h : n ≤ N) (g : Test A n) (z : Word A N) (d : ℕ) :
    coeff d (projection hc hp y h (fun x => PowerSeries.C (g x)) z) =
      coefficient hc hp y d n N ⟨h⟩ g z := by
  rw [projection,response_expansion _ (energy_zero _ _)]
  simp only [Cell.path_eq,coefficient,extract,Finset.sum_apply,Pi.smul_apply]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  apply congrArg (_ • ·)
  exact (Meet.Coefficient.backward_apply _ _ _ _ _ _).symm

theorem expand (h : n ≤ N) (g : Word A n → Direction) (d : ℕ) :
    (fun z => coeff d (projection hc hp y h g z)) = ∑ j ∈ range (d+1),
      coefficient hc hp y (d-j) n N ⟨h⟩ (fun x => coeff j (g x)) := by
  funext z
  rw [Finset.sum_apply,projection,Actual.Ancestor.Marginal.Grade.convolution]
  exact sum_congr rfl fun j _ => real hc hp y h (fun x => coeff j (g x)) z (d-j)

end Posterior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
