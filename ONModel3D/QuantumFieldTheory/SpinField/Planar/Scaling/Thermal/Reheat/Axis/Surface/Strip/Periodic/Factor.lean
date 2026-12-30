module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic.Network
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Matrix.Clock.Network
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Matrix.Clock.Network
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Matrix.Factor
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FinCases

/-! Relabeling and disjoint union of periodic networks identify the two
time gluings with the double period and two independent copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Equator.Loop.Time
open Planar.Recovery.Plane.Pressure.Thermal (Network period)
open Planar.Recovery.Plane.Pressure.Thermal.Matrix (Layer network Vertex)
open scoped ComplexOrder Topology Matrix.Norms.L2Operator

variable (β : Length.Band)
open Planar.Recovery.Plane.Pressure.Thermal.Network (sigma sigma_uncurry_preserving)
open Planar.Recovery.Plane.Pressure.Thermal.Clock (next twistedEquiv twistedEquiv_next siteCopies edgeCopies)

variable {V V' E E' : Type} [Fintype V] [Fintype V'] [Fintype E] [Fintype E']
    [DecidableEq E] [DecidableEq E']

/-- Relabel the sites and bonds without changing the fully coupled partition. -/
theorem partition_congr (G : Network V E) (G' : Network V' E')
    (v : V ≃ V') (e : E ≃ E')
    (hs : ∀ q, v (G.start q) = G'.start (e q))
    (ht : ∀ q, v (G.stop q) = G'.stop (e q)) :
    partition β G Finset.univ = partition β G' Finset.univ := by
  let c := MeasurableEquiv.piCongrLeft (fun _ : V' => Circle) v
  have hc : MeasurePreserving c (XY.product V) (XY.product V') :=
    measurePreserving_piCongrLeft (fun _ : V' => XY.uniform) v
  rw [partition,partition,← hc.integral_comp' (weight β G' Finset.univ)]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  change weight β G Finset.univ z = weight β G' Finset.univ (c z)
  rw [weight_sum,weight_sum]
  apply congrArg Real.exp
  rw [← e.sum_comp (fun q : E' => (β : ℝ) * XY.re (c z (G'.start q)/c z (G'.stop q)))]
  exact Finset.sum_congr rfl fun q _ => by
    rw [← hs q,← ht q]
    simp only [c,MeasurableEquiv.piCongrLeft_apply_apply]

variable {I : Type} {Vs Es : I → Type}

variable [Fintype I] [∀ i, Fintype (Vs i)] [∀ i, Fintype (Es i)]
    [DecidableEq I] [∀ i, DecidableEq (Es i)]

theorem partition_sigma (F : ∀ i, Network (Vs i) (Es i)) :
    partition β (sigma F) Finset.univ = ∏ i, partition β (F i) Finset.univ := by
  let e := (MeasurableEquiv.piCurry (fun i (_ : Vs i) => Circle)).symm
  have hp : MeasurePreserving e (Measure.pi (fun i => XY.product (Vs i)))
      (XY.product (Σ i, Vs i)) := sigma_uncurry_preserving
  have hw (z : ∀ i, Vs i → Circle) :
      weight β (sigma F) Finset.univ (e z) = ∏ i, weight β (F i) Finset.univ (z i) := by
    simp only [weight_sum, Fintype.sum_sigma, ← Real.exp_sum]
    rfl
  unfold partition
  rw [← hp.integral_comp' (weight β (sigma F) Finset.univ)]
  simp_rw [hw]
  exact integral_fintype_prod_eq_prod (fun i => weight β (F i) Finset.univ)

/-- The log partition of a network presented as disjoint components
is the sum of the component log partitions. -/
theorem value_sigma_congr (G : Network V E) (F : ∀ i, Network (Vs i) (Es i))
    (v : V ≃ Σ i, Vs i) (e : E ≃ Σ i, Es i)
    (hs : ∀ q, v (G.start q) = ⟨(e q).1,(F (e q).1).start (e q).2⟩)
    (ht : ∀ q, v (G.stop q) = ⟨(e q).1,(F (e q).1).stop (e q).2⟩) :
    value β G Finset.univ = ∑ i, value β (F i) Finset.univ := by
  simp only [value]
  rw [partition_congr β G (sigma F) v e hs ht,partition_sigma,
    Real.log_prod (fun i _ => (partition_pos β (F i) Finset.univ).ne')]

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Switching sheets at the seam produces the fully coupled network
of twice the temporal period. -/
theorem value_true (L : ℕ+) (f g : X → X) :
    value β (period (next L true) f g) Finset.univ =
      value β (network (2*L) f g) Finset.univ := by
  let v := (twistedEquiv L).prodCongr (Equiv.refl X)
  let e := v.prodCongr (Equiv.refl (Fin 3))
  apply congrArg Real.log (partition_congr β _ _ v e (fun _ => rfl) ?_)
  rintro ⟨⟨t,x⟩,j⟩
  fin_cases j
  · exact Prod.ext (twistedEquiv_next L t) rfl
  · rfl
  · rfl

/-- Retaining the sheet at the seam gives two independent copies
of the original Haar network. -/
theorem value_false (L : ℕ+) (f g : X → X) :
    value β (period (next L false) f g) Finset.univ =
      2 * value β (network L f g) Finset.univ := by
  have he := value_sigma_congr β (period (next L false) f g)
    (fun _ : Bool => network L f g) (siteCopies L X) (edgeCopies L X)
    (fun _ => rfl) (ht := ?_)
  · rw [he,Fintype.sum_bool,two_mul]
  · rintro ⟨⟨⟨b,t⟩,x⟩,j⟩
    fin_cases j
    · change (⟨(next L false (b,t)).1,((next L false (b,t)).2,x)⟩ :
        Σ _ : Bool, Vertex L X) = ⟨b,(t+1,x)⟩
      simp only [next,Bool.xor_false,ite_self]
    · rfl
    · rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic
end
