module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Patch

/-! When the upper rows are integrated out, only exterior records
at or below the observed generation can be retained by the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Raw (Draw Evidence Probe Weight)
open Frontier.Letter.Physical (daughter extract common feed stopped)
open Experiment (Layout)
open Recovery.Letter (Word)
open scoped Classical

variable {B U : Type} {m : ℕ} {L : Layout m} {b : U → B}
    {x y : Draw L.region (L.State B U)} {i j : L.Index}
    {z : ↥L.nodes}


open Sensor (board parent pins children label cell pixel)
open History (Stage grade Disclosure)

variable {σ : Sensor L} {s : List (Stage (Word B m × U))}
    {T : Type} {t : T}
open Issue (one source)
open StatisticalMechanics

open Frontier.Letter.Physical (Closed)

variable {O : Finset Site} {h : ℕ} {Q : Ports (L.State B U)} {n : ℕ}
open Raw.Exchange (patch splice Access)
variable {I S : Finset Site} {R : Finset L.Index} {a : Mask s.length}
    {u v w : L.State B U}

namespace Target

variable (d : Target L b s h O Q)

def Outer :=
  ∀ x y, (∀ i, L.level i ≤ h+1 →
    (∀ j, ∀ hj : j ∈ O, ¬ Below L (.inr (d.top j hj)) i) → x i = y i) →
    ∀ j ∉ O, Q.all j x y

theorem Outer.off (ho : d.Outer)
    (hr : ∀ i ∈ R, L.level i ≤ h+1 →
      ∃ j, ∃ hj : j ∈ O, Below L (.inr (d.top j hj)) i)
    (u v : L.State B U) : ∀ j ∉ O, Q.all j (patch R u v) u := by
  refine ho _ _ fun i hi hu => ite_eq_right fun e => ?_
  obtain ⟨j,hj,hg⟩ := hr _ e hi
  exact hu j hj hg

end Target

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
