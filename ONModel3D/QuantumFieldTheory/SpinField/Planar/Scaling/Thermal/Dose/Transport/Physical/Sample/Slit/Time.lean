module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Slit.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Translate
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! Recenter bounded lattice observations at a specified time.
A time gap before their first layer or after their last gives the
corresponding number of steps of the actual plane transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum predict)
open Cross.Plane (State heat rep value)
open Transfer (plane)
open Rank (Patch element)
open Positive.Opposite (reverse)
open FixedCenter.Large.Projection (lift inner_lift)
open InnerProductSpace (rankOne)
open ContinuousLinearMap (adjoint)
open Stiffness.Markov (upper lower reindex mirror)

variable {h : ℕ} {X Y : Observable}

open Mixing.Purify (recenter read_eq)
open NonGaussian.Threshold (free_at_chi)
open Stiffness.Markov (mirror_apply)

def transport (v : Site) (F : Observable) : Observable :=
  F.comp ⟨shift v,continuous_pi fun _ => continuous_apply _⟩

def atTime (p : ℤ) (F : Observable) := transport (Pi.single 2 p) F

theorem transport_apply (v : Site) (F : Observable) (σ : SpinConfiguration 2) :
    transport v F σ = F (shift v σ) := rfl

theorem transport_add (u v : Site) (F : Observable) :
    transport u (transport v F) = transport (u+v) F := by
  refine ContinuousMap.ext fun σ => congrArg F ?_
  funext z
  exact congrArg σ (add_assoc u v z).symm

theorem time_add (p q : ℤ) (F : Observable) :
    atTime p (atTime q F) = atTime (p+q) F := by
  rw [atTime,atTime,atTime,transport_add,Pi.single_add]

@[simp] theorem time_zero (F : Observable) : atTime 0 F = F := by
  refine ContinuousMap.ext fun σ => congrArg F ?_
  funext z
  change σ (Pi.single 2 0 + z) = σ z
  simp

theorem time_upper {b p : ℤ} (hx : DependsOn X (Stiffness.Markov.upper 2 b)) :
    DependsOn (atTime p X) (Stiffness.Markov.upper 2 (p+b)) := by
  intro σ τ h
  apply hx
  intro z hz
  refine h (Pi.single 2 p + z) ?_
  change p+b ≤ (Pi.single 2 p + z : Site) 2
  rw [Pi.add_apply,Pi.single_eq_same]
  exact add_le_add_right hz p

theorem time_lower {b p : ℤ} (hx : DependsOn X (Stiffness.Markov.lower 2 b)) :
    DependsOn (atTime p X) (Stiffness.Markov.lower 2 (p+b)) := by
  intro σ τ h
  apply hx
  intro z hz
  refine h (Pi.single 2 p + z) ?_
  change (Pi.single 2 p + z : Site) 2 ≤ p+b
  rw [Pi.add_apply,Pi.single_eq_same]
  exact add_le_add_right hz p

theorem mirror_time (p : ℤ) (F : Observable) :
    reverse (atTime p F) = atTime (-p) (reverse F) := by
  refine ContinuousMap.ext fun σ => congrArg F ?_
  funext z
  change σ (mirror 2 0 (Pi.single 2 p + z)) = σ (Pi.single 2 (-p) + mirror 2 0 z)
  apply congrArg σ
  funext k
  by_cases hk : k = 2
  · subst k
    rw [mirror_apply,Pi.add_apply,Pi.single_eq_same,Pi.add_apply,Pi.single_eq_same,mirror_apply]
    omega
  change QFTInfra.LatticeMaximalCorrelation.axisReflection 2 (2*0) _ _ = _
  simp [Stiffness.Markov.mirror,QFTInfra.LatticeMaximalCorrelation.axisReflection,hk]

theorem recenter_time (p : ℕ) (F : Observable) : recenter p F = atTime (-(p:ℤ)) F := by
  refine ContinuousMap.ext fun σ => congrArg F ?_
  funext z
  apply congrArg σ
  change (Transfer.move p).symm z = Pi.single 2 (-(p:ℤ)) + z
  rw [Equiv.symm_apply_eq]
  change z = Pi.single 2 (p:ℤ) + (Pi.single 2 (-(p:ℤ)) + z)
  rw [← add_assoc,← Pi.single_add,add_neg_cancel,Pi.single_zero,zero_add]

theorem reverse_lower (hy : DependsOn Y (Stiffness.Markov.upper 2 0)) :
    DependsOn (reverse Y) (Stiffness.Markov.lower 2 0) := by
  intro σ τ h
  apply hy
  intro z hz
  apply h (mirror 2 0 z)
  change mirror 2 0 z 2 ≤ 0
  rw [mirror_apply]
  change 0 ≤ z 2 at hz
  omega

theorem past (hx : DependsOn X (Stiffness.Markov.lower 2 0)) (m : ℕ) :
    project0 (atTime (-(m:ℤ)) X) = (heat^m) (project0 X) := by
  have h := Mixing.transition_pow (p := 0) hx m
  rw [zero_add,← read_eq,← read_eq,Mixing.transition_embed_pow] at h
  simp only [Mixing.Purify.read,recenter_time,Nat.cast_zero,neg_zero,time_zero] at h
  exact Cross.Plane.embed.injective h

theorem future (hy : DependsOn Y (Stiffness.Markov.upper 2 0)) (m : ℕ) :
    project0 (atTime (m:ℤ) Y) = (heat^m) (project0 Y) := by
  rw [← project_reverse (atTime _ _),mirror_time,past (reverse_lower hy),project_reverse]

theorem ordered (hx : DependsOn X (Stiffness.Markov.lower 2 0)) (hy : DependsOn Y (Stiffness.Markov.upper 2 0)) :
    (∫ σ, X σ * Y σ ∂vacuum) = ⟪project0 X,project0 Y⟫_ℝ := by
  have h : DependsOn (reverse (reverse X)) (Stiffness.Markov.lower 2 0) := by rwa [reverse_twice]
  rw [← project_reverse X,real_inner_comm,folded (reverse_lower hy) h,reverse_twice]
  exact integral_congr_ae (.of_forall fun _ => mul_comm ..)

theorem shifted_integral (v : Site) (X : Observable) :
    (∫ σ, transport v X σ ∂vacuum) = ∫ σ, X σ ∂vacuum :=
  Stress.Fixed.Construction.Transfer.invariant
    ((NonGaussian.Threshold.reflected free_at_chi).1.stationary v) X.continuous.measurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit
end
