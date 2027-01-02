module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Step
import Mathlib.Tactic.Positivity

/-! A full fine-box norm bound for the actual posterior, including tests supported up to the outer boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Estimate

open Finset Reference
open PowerSeries (coeff constantCoeff)
open WordJet (Direction)
open Actual Actual.Ancestor
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine le_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Power (Pair)
open Potential.Posterior (Envelope tableAt channel background from_jet)
open Backward (kernel covariance)
open Chain.Scale.Report.Gain.Carrier.Balance (attach)
open Marginal.Correction (reciprocal)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N n s k r : ℕ} {K : Channel (width m) A}
    {p q : Letters A} {C D E : ℝ}
    (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S x, 0 < entries q S x) (y : ℕ → Pair A s)

variable {f : Word A (combine N m) → Direction}

def price (k : ℕ) (D : ℝ) := D*((k:ℝ)+1)*reciprocal k D

set_option maxHeartbeats 1400000 in
include hq in
theorem rough (hr : 0 < r) (he : K.push p = q)
    (hW : BoundedJet (tableAt (m := m) hp N) k (2*(2*r)) D (background y m N))
    (hI : BoundedJet (tableAt (m := m) hp N) k ((k+1)*(2*r)) D (background y m N))
    (hf : Potential.Posterior.Envelope p k (2*(2*r)) E f) :
    Potential.Posterior.Envelope q k r (price k D*E) (kernel hc hp y N f) := by
  let P := tableAt (m := m) hp N
  let J := attach P (channel hc N)
  have lift (a : ℕ) (ha : 0 < a) (g : Word A (combine N m) → Direction) (U : ℝ) :
      BoundedJet P k a U g → BoundedJet J k a U (g ∘ Prod.fst) :=
    (bounded_pull (input_pull P (channel hc N)) ha _ g).mpr
  have ho : ∀ z : Word A (combine N m) × Word A N,
      constantCoeff ((background y m N ∘ Prod.fst) z) = 1 :=
    fun z => Marginal.weight_one _ _ z.1
  have hi := Marginal.Correction.project_inverse Prod.snd (by positivity : 0 < 2*r)
    ho (lift _ (by positivity) _ _ hI)
  have hb := ((lift _ (by positivity) _ _ hW).product
    (lift _ (by positivity) _ _ (hf.jet hp (by positivity)))).project_bound Prod.snd
  have hc' : D*(((k:ℝ)+1)*E)*reciprocal k D = price k D*E := by
    rw [price,← mul_assoc,mul_right_comm]
  rw [← hc']
  apply from_jet hq hr
  apply (bounded_pull (output_box hp hq (Meet.Terminal.support hc N) he) hr _ _).mp
  unfold kernel
  rw [← reverse_lift]
  exact hb.product hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Estimate
end
