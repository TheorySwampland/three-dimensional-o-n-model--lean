module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Closed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Closed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Reflect

/-! A reflected stream supported away from every magnetic point performs zero work. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave

open Critical Filter MeasureTheory QFTInfra.Foundation
open Recovery.Plane (future)
open Stress (strain)
open Selection.Observation.Estimate.Discrete.Common.Stokes
  (Potential velocity velocity_compact velocity_trace)
open Selection.Network.Eliminate.Origin.Cap.Traction (strain_continuous)
open Equator.Rigid.Special.Axis.Divergence.Field
  (timeFlip timeFlip_point timeFlip_twice timeSign reflected reflected_compact reflected_places
    velocity_reflected strain_places places places_compact integral_flip integrable_places)
open scoped Topology Matrix ContDiff InnerProductSpace ComplexConjugate

open Equator.Rigid.Special.Axis.Divergence.Field (velocity_places fderiv_flip)

variable {P : Potential} {Q : FieldLaw 2} {F : Entries}

def drift (P : Potential) : Motion.Velocity := fun j => velocity P j

theorem solenoidal (hP : ∀ i j, HasCompactSupport ⇑(P i j)) :
    Motion.Solenoidal (drift P) := by
  refine ⟨fun i => (velocity P i).smooth ⊤,velocity_compact hP,fun x => ?_⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (velocity_trace P x)
  change fderiv ℝ (velocity P i) x (Pi.single i 1) =
    (fderiv ℝ (velocity P i) x (Pi.single i 1) + fderiv ℝ (velocity P i) x (Pi.single i 1)) / 2
  ring

theorem no_motion (hP : ∀ i j, HasCompactSupport ⇑(P i j))
    (hPf : places P ⊆ future) (p : Scalar.Probe) :
    p.position ∈ Motion.zone (drift (reflected P)) 0 := by
  refine ⟨fun _ _ he => p.positive.2 (congrFun he 0),fun k i => ?_⟩
  refine notMem_tsupport_iff_eventuallyEq.mp fun hk => ?_
  obtain ⟨a,b,hx⟩ := Set.mem_iUnion₂.mp (velocity_places (reflected_compact hP) i hk)
  have hs : 0 < (timeFlip *ᵥ p.position k) 0 :=
    hPf (Set.mem_iUnion₂.mpr ⟨a,b,reflected_places hx⟩)
  simp [timeFlip,Matrix.mulVec_diagonal] at hs
  exact (p.positive.1 k).not_ge hs.le

theorem fixed_force (hw : Motion.Ward Q F) (hP : ∀ i j, HasCompactSupport ⇑(P i j))
    (hPf : places P ⊆ future) (p : Scalar.Probe) :
    Motion.force F p.label (drift (reflected P)) p.position = 0 := by
  have he := hw p.label _ (solenoidal (reflected_compact hP)) _ _ (no_motion hP hPf p)
  simp only [smul_zero,add_zero] at he
  exact he.unique (hasDerivAt_const (0:ℝ) _)

private theorem contract (v : Fin 3 → RealTest) (x : Point 2) (T : Fin 3 → Fin 3 → ℂ)
    (hs : ∀ i j, T i j = T j i) :
    ∑ i, ∑ j, strain v x i j • T i j =
      ∑ i, ∑ j, fderiv ℝ (v j) x (Pi.single i 1) • T i j := by
  let A (i j : Fin 3) := fderiv ℝ (v j) x (Pi.single i 1) • T i j
  have he (i j) : strain v x i j • T i j = (1/2:ℝ) • (A i j + A j i) := by
    unfold A
    rw [hs j i,← add_smul,smul_smul]
    congr 1
    rw [strain,Matrix.of_apply]
    ring
  simp only [he,← Finset.smul_sum,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => A j i),← two_smul ℝ,smul_smul,
    one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul]

theorem resting (hw : Motion.Ward Q F) (hP : ∀ i j, HasCompactSupport ⇑(P i j))
    (hPf : places P ⊆ future) (p : Scalar.Probe)
    (T : Point 2 → Fin 3 → Fin 3 → ℂ) (hs : ∀ x i j, T x i j = T x j i)
    (he : ∀ x ∈ future, ∀ i j, T x i j =
      ((timeSign i * timeSign j * F p.n p.label p.position i j (timeFlip *ᵥ x) : ℝ) : ℂ)) :
    (∫ x, ∑ i, ∑ j, strain (velocity P) x i j • T x i j) = 0 := by
  have hz := congrArg Complex.ofReal (fixed_force hw hP hPf p)
  rw [Complex.ofReal_zero,Motion.force,← integral_flip,← integral_complex_ofReal] at hz
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) hz
  dsimp only
  rw [contract _ _ _ (hs x),Motion.density,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd := fderiv_flip (velocity P j).differentiable _ (velocity_reflected P j) (timeFlip *ᵥ x) i
  rw [timeFlip_twice] at hd
  rw [drift,Rotation.axis,hd]
  by_cases hx : x ∈ places P
  · rw [he _ (hPf hx),Complex.real_smul,← Complex.ofReal_mul]
    congr 1
    ring
  · rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (velocity_places hP j h))]
    simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave
end
