module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Shift.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Charge

/-! Use identical interpolation abscissas in the two finite records. The coefficient of their difference contains one unweighted term and finitely many scaled real comparisons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Shift

open Finset Reference Filter MeasureTheory NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Chain.Scale.Report.Gain.Carrier.Balance (crop display)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Actual.Update.Ring (Step input moment_iff input_two input_le)
open Actual.Update.Power (Form Pair vary_form centralMap applyTo)
open Actual.Reverse (normAt Test Row)
open Fold.Potential (mixed)
open Real (exp)
open scoped Classical Topology

local notation "τ" => StatisticalMechanics.move
local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {s k d n m M N a : ℕ} {q z : Letters A} {K : Channel (width m) A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {δ D : ℝ} {u : Site}
open Fold.Potential (signal)
open Fold.Potential.Cell (children children_apply probe_eq path_eq mixed_eq finite)
open Fold.Potential.Posterior (background channel tableAt)
open Actual.Ancestor.Marginal (energySeries energy_zero)
open Actual.Ancestor.Marginal.Grade (probe path quotient mean variable_test)
open Actual.Update.Power (extract)
open Actual.Jet (point curve)
open Chain.Scale.Report.Gain.Carrier (energy)
open PowerSeries (coeff)
open Meet.Taylor (response)
variable (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (y v : ℕ → Pair A s) (n : ℕ)
    (hf : τ (width m • u) (box (combine M m)) ⊆ box (combine N m))
    (hg : τ u (box M) ⊆ box N)

def expansion :=
  difference hc hq 0 (v n,v n) hf hg +
    ∑ d ∈ range n, extract ((n+1)^2) n (fun t =>
      difference hc hq (d+1) (curve y n t,signal v n t) hf hg)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem probe_move (t : ℝ) :
    probe n (children m M (fun j => (v j).1) ∘ crop hf) t =
      central m M (signal v n t).1 ∘ crop hf := by
  rw [← probe_eq]
  funext x
  simp only [probe,Finset.sum_apply,Function.comp_apply,Pi.smul_apply]

theorem moved_coeff (d : ℕ) (H V : Layers A) (x : Word A N) :
    moved hc hq d H V hf x = coeff d
      (response ((tableAt hq N).posterior (channel hc N) x)
        (energy H (combine N m)) (central m M V ∘ crop hf)) :=
  Meet.Coefficient.backward_apply _ _ _ _ _ _

set_option maxHeartbeats 850000 in
theorem expansion_eq (x : Word A N) :
    coeff n (Backward.kernel hc hq y N
      (children m M (fun j => (v j).1) ∘ crop hf) x) -
    finite hc hq y v n M (crop hg x) = expansion hc hq y v n hf hg x := by
  let p := (tableAt hq N).posterior (channel hc N) x
  let H := energySeries (fun j => (y j).1) (combine N m)
  let f := children m M (fun j => (v j).1) ∘ crop hf
  have he : Backward.kernel hc hq y N f x = quotient p H f := by
    simp only [quotient,mean,PowerSeries.smul_eq_C_mul]
    rfl
  rw [he,variable_test p (energy_zero _ _)]
  simp only [expansion,finite,Fold.Potential.Cell.primary,Fold.Potential.Cell.secondary,
    Fold.Potential.Cell.diagonal,difference,Pi.add_apply,Finset.sum_apply,extract,
    Pi.smul_apply,smul_sub,Finset.sum_sub_distrib,
    f,Function.comp_apply,children_apply,path_eq,probe_move,moved_coeff,mixed_eq,Meet.Taylor.zero]
  exact add_sub_add_comm _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Shift
end
