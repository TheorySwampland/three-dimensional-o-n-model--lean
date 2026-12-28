module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Transition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Borel

/-! The lattice transition also propagates every bounded Borel
probe supported below the plane, without a continuity assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Stress.Fixed (Observable)
open CenterPlane (observed_mono observed_le measurable_observed)
open Stiffness.Markov (given given_upper reindex_symm lower upper)
open Positive.Transfer (plane atPlane advance preserving phase)
open Positive.Cross (Space backward)

variable {X : Observable} {p : ℕ}

theorem at_borel (h : IsBoundedObservable X) (p : ℕ) :
    atPlane p (borel p X) =ᵐ[vacuum] given Positive.Transfer.law (plane p) X := by
  filter_upwards [(preserving p).quasiMeasurePreserving.ae (borel_ae h p)] with σ hσ
  exact hσ.trans (congrArg (given Positive.Transfer.law (plane p) X) (reindex_symm _ σ))

theorem borel_eq {x : Space} (h : IsBoundedObservable X)
    (hx : given Positive.Transfer.law (plane p) X =ᵐ[vacuum] atPlane p x) :
    borel p X = x := by
  apply Lp.ext
  refine (borel_ae h p).trans ?_
  filter_upwards [(backward p).quasiMeasurePreserving.ae hx] with σ hσ
  exact hσ.trans (congrArg (⇑x) (reindex_symm (Positive.Transfer.move p).symm σ))

theorem borel_step (h : IsBoundedObservable X) (hx : DependsOn X (Stiffness.Markov.lower 2 (p:ℤ))) :
    borel (p+1) X = transition (borel p X) := by
  have ht : plane (p+1) ⊆ Stiffness.Markov.upper 2 (p:ℤ) := by
    intro x hu
    change x 2 = (↑(p+1) : ℤ) at hu
    change (p:ℤ) ≤ x 2
    omega
  have hu := given_upper NonGaussian.Threshold.betaChi_pos Positive.Transfer.phase 2 (p:ℤ)
    (h.integrable Positive.Transfer.law) (measurable_observed h.1 hx).stronglyMeasurable
  have he := hu.trans (at_borel h p).symm
  apply borel_eq h
  refine (condExp_condExp_of_le (observed_mono ht) (observed_le 2 _)).symm.trans
    ((condExp_congr_ae he).trans ?_)
  exact advance ((Lp.memLp (borel p X)).integrable one_le_two) (transition_plane _)

theorem borel_pow (h : IsBoundedObservable X) (hx : DependsOn X (Stiffness.Markov.lower 2 (p:ℤ))) (n : ℕ) :
    borel (p+n) X = (transition^n) (borel p X) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh : DependsOn X (Stiffness.Markov.lower 2 ((p+n:ℕ):ℤ)) :=
      hx.mono fun x he => le_trans (show x 2 ≤ (p:ℤ) from he) (by omega)
    rw [← Nat.add_assoc,borel_step h hh,ih,pow_succ']
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
