module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Chart.Network
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Relabeling a finite angle network preserves its Haar partition.
A family of disjoint networks has the product of the partitions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Network

open MeasureTheory StatisticalMechanics PhaseDiagram
open Set
open NonGaussian (betaChi)

variable {V V' E E' : Type} [Fintype V] [Fintype V'] [Fintype E] [Fintype E']
    [DecidableEq E] [DecidableEq E']

/-- Relabel the sites and bonds without changing the fully coupled partition. -/
theorem partition_congr (G : Network V E) (G' : Network V' E')
    (v : V ≃ V') (e : E ≃ E')
    (hs : ∀ q, v (G.start q) = G'.start (e q))
    (ht : ∀ q, v (G.stop q) = G'.stop (e q)) :
    G.partition Finset.univ = G'.partition Finset.univ := by
  let c := MeasurableEquiv.piCongrLeft (fun _ : V' => Circle) v
  have hc : MeasurePreserving c (XY.product V) (XY.product V') :=
    measurePreserving_piCongrLeft (fun _ : V' => XY.uniform) v
  rw [partition,partition,← hc.integral_comp' (G'.weight Finset.univ)]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  change G.weight Finset.univ z = G'.weight Finset.univ (c z)
  rw [weight_sum,weight_sum]
  apply congrArg Real.exp
  rw [← e.sum_comp (fun q : E' => betaChi * XY.re (c z (G'.start q)/c z (G'.stop q)))]
  exact Finset.sum_congr rfl fun q _ => by
    rw [← hs q,← ht q]
    simp only [c,MeasurableEquiv.piCongrLeft_apply_apply]

variable {I : Type} {Vs Es : I → Type}

/-- Form the disjoint family of the component edge lists. -/
def sigma (F : ∀ i, Network (Vs i) (Es i)) : Network (Σ i, Vs i) (Σ i, Es i) where
  start q := ⟨q.1,(F q.1).start q.2⟩
  stop q := ⟨q.1,(F q.1).stop q.2⟩

variable [Fintype I] [∀ i, Fintype (Vs i)] [∀ i, Fintype (Es i)]
    [DecidableEq I] [∀ i, DecidableEq (Es i)]

omit [DecidableEq I] in
private theorem sigma_uncurry_preserving :
    MeasurePreserving (MeasurableEquiv.piCurry (fun i (_ : Vs i) => Circle)).symm
      (Measure.pi fun i => XY.product (Vs i)) (XY.product (Σ i, Vs i)) := by
  let e := (MeasurableEquiv.piCurry (fun i (_ : Vs i) => Circle)).symm
  refine ⟨e.measurable,(Measure.pi_eq fun s _ => ?_).symm⟩
  have hpre : e ⁻¹' (Set.pi Set.univ s) =
      Set.pi Set.univ (fun i => Set.pi Set.univ (fun j => s ⟨i,j⟩)) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_univ_pi,e,MeasurableEquiv.coe_piCurry_symm,Sigma.forall]
    exact Iff.rfl
  rw [e.map_apply,hpre,Measure.pi_pi,Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ => Measure.pi_pi _ _

theorem partition_sigma (F : ∀ i, Network (Vs i) (Es i)) :
    (sigma F).partition Finset.univ = ∏ i, (F i).partition Finset.univ := by
  let e := (MeasurableEquiv.piCurry (fun i (_ : Vs i) => Circle)).symm
  have hp : MeasurePreserving e (Measure.pi (fun i => XY.product (Vs i)))
      (XY.product (Σ i, Vs i)) := sigma_uncurry_preserving
  have hw (z : ∀ i, Vs i → Circle) :
      (sigma F).weight Finset.univ (e z) = ∏ i, (F i).weight Finset.univ (z i) := by
    simp only [weight_sum, Fintype.sum_sigma, ← Real.exp_sum]
    rfl
  unfold partition
  rw [← hp.integral_comp' ((sigma F).weight Finset.univ)]
  simp_rw [hw]
  exact integral_fintype_prod_eq_prod (fun i => (F i).weight Finset.univ)

/-- The log partition of a network presented as disjoint components
is the sum of the component log partitions. -/
theorem value_sigma_congr (G : Network V E) (F : ∀ i, Network (Vs i) (Es i))
    (v : V ≃ Σ i, Vs i) (e : E ≃ Σ i, Es i)
    (hs : ∀ q, v (G.start q) = ⟨(e q).1,(F (e q).1).start (e q).2⟩)
    (ht : ∀ q, v (G.stop q) = ⟨(e q).1,(F (e q).1).stop (e q).2⟩) :
    G.value Finset.univ = ∑ i, (F i).value Finset.univ := by
  simp only [value]
  rw [partition_congr G (sigma F) v e hs ht,partition_sigma,
    Real.log_prod (fun i _ => ((F i).partition_pos Finset.univ).ne')]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Network
end
