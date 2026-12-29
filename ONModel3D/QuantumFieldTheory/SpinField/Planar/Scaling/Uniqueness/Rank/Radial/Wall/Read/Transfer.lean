module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Regular

/-! A magnetic observation measurable inside the physical sphere can be
read in the normalized field on the same ball. The change of field unit
preserves both norms and all pairings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Stress (WardMoments magneticExtension)
open Stress.Insertion.Radial (Space flow BoundedOrbit)
open Stress.Multiple.Expansion.Window
open Planar.Recovery.Layer.Match.Sphere (Row)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {ι : Type} [Fintype ι] {A : Table ι} {s : Spacing}

open FirstZero (RegularLaw)
open Stress.Shear.Net (Inside localSpace)
open Planar.Recovery.Strong.Magnetic (info)
open Planar.Recovery.Strong.Exterior (Cylinder)
open Thermal.Bond (probe)

theorem preserves (Q : FieldLaw 2) :
    MeasurePreserving (fun ω : Field 2 => gain Q • ω) Q.toMeasure (normalizedLaw Q).toMeasure :=
  ⟨(continuous_const_smul _).measurable,(ProbabilityMeasure.toMeasure_map ..).symm⟩

def pull (Q : FieldLaw 2) : Magnetic (normalizedLaw Q) →ₗᵢ[ℝ] Magnetic Q :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (preserves Q)

theorem pull_ae {x : Magnetic (normalizedLaw Q)} {X : Field 2 → ℝ}
    (hx : (x : Field 2 → ℝ) =ᵐ[(normalizedLaw Q).toMeasure] X) :
    ⇑(pull Q x) =ᵐ[Q.toMeasure] fun ω => X (gain Q • ω) :=
  (Lp.coeFn_compMeasurePreserving x (preserves Q)).trans
    ((preserves Q).quasiMeasurePreserving.ae_eq_comp hx)

def localBall (Q : FieldLaw 2) := localSpace (normalizedLaw Q) 0 quarter.val

theorem test_mem (hg : 0 < gain Q) (hm : RegularLaw (normalizedLaw Q))
    {F : Thermal.Bond.Test} (hf : Cylinder interior F) :
    probe Q F ∈ (pull Q) '' (localBall Q : Set (Magnetic (normalizedLaw Q))) := by
  obtain ⟨I,P,hP⟩ := hf
  let g (i : ↥I) : SpinTest 2 := i.val.val
  have hi (i : ↥I) : Inside 0 quarter.val (g i) := by
    refine ⟨i.val.property.1, fun x hx => ?_⟩
    rw [sub_zero]
    exact (i.val.property.2 hx).2
  let A := fun z : ↥I → ℝ => P ((gain Q)⁻¹ • z)
  have ha : Continuous A := P.continuous.comp (continuous_const_smul _)
  let X := fun ω : Field 2 => A (fun i => ω (g i))
  have hx : MemLp X 2 (normalizedLaw Q).toMeasure := by
    refine MemLp.of_bound ((ha.comp (continuous_pi fun i =>
      continuous_eval_const (g i))).aestronglyMeasurable) ‖P‖ ?_
    exact .of_forall fun _ => P.norm_coe_le_norm _
  refine ⟨hx.toLp X,Stress.Shear.Net.Law.local_mem hm hi ha.measurable hx,?_⟩
  apply Lp.ext
  refine (pull_ae hx.coeFn_toLp).trans (EventuallyEq.trans ?_
    (BoundedContinuousFunction.coeFn_toLp 2 Q.toMeasure ℝ F).symm)
  refine .of_forall fun ω => ?_
  rw [hP]
  apply congrArg P
  funext i
  change (gain Q)⁻¹ * (gain Q * ω (g i)) = ω (g i)
  rw [inv_mul_cancel_left₀ hg.ne']

theorem preimage (hg : 0 < gain Q) (hm : RegularLaw (normalizedLaw Q))
    {v : Magnetic Q} (hv : AEStronglyMeasurable[info interior] v Q.toMeasure) :
    ∃ x ∈ localBall Q, pull Q x = v := by
  have he : IsClosed (localBall Q : Set (Magnetic (normalizedLaw Q))) :=
    Submodule.isClosed_topologicalClosure _
  have hc := (pull Q).isometry.isClosedEmbedding.isClosedMap _ he
  change v ∈ (pull Q) '' (localBall Q : Set (Magnetic (normalizedLaw Q)))
  rw [← hc.closure_eq]
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨F,hF,hF'⟩ := Wall.approximate hv hε
  exact ⟨_,test_mem hg hm hF,hF'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
