module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Pulse.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Pulse.Isometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Physical
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Physical

/-! The magnetic subtheory embeds into the ambient physical net at
every open region. The embedding is fixed by all real pulse words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

open Critical Critical.Interaction Filter MeasureTheory
open QFTInfra.WightmanAxiom
open Equator.Rigid (line)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Probe (Letter)
open Equator.Projection.Gevrey (windows)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ℂ → H →L[ℂ] H} {Ω : H} {B : Cut → H →L[ℂ] H}
variable {S : LatticeFamily} {η c R : ℝ}
    (hS : IsRawField S) (hg : Growth η c R) (hη : 0 < η) (hc : 0 < c)
    (hR : 0 < R) (hQ : Q ∈ family S) (hline : Strict (line Q) η)
variable (hM : Reconstructs Q M W) {T : Probe.Traces hM.1}
    (h : Wick T C Ω B)
variable {G : Ground H} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A : JointField 2 E (Fin 2)}

include hS hg hη hc hR hQ hline h

theorem embedding (a : Location G C B) (hΩ : G.vacuum = Ω)
    (D : Equator.Projection.Entire.System A (windows (5/4))) (hl : A.IsLocal) (hw : A.Represents W) :
    ∃ I : E →ₗᵢ[ℂ] cyclic C Ω B, MagneticNet.LocalEmbedding
      (MagneticNet.ground D hl hw hM.2.2.2.1) G ((cyclic C Ω B).subtypeₗᵢ.comp I) ∧
      ∀ w : List Letter, Tendsto
        (fun n => h.restrict.product n w (origin C Ω B)) atTop
        (𝓝 (I (A.vector (w.map Letter.entry)))) := by
  obtain ⟨I,hvac,hI⟩ := strong_lift hS hg hη hc hR hQ hline hM h.restrict h.total
    D.regular D.adjoint hw hM.2.2.2.1
  refine ⟨I,MagneticNet.local_of_weak D hl hw hM.2.2.2.1 _ ?_ ?_,hI⟩
  · change (I A.vacuum.val).val = _
    rw [hvac,hΩ]
    rfl
  intro O K hK u v b hb
  exact weak hS hQ h a hK u v b hb (fun w => I (A.vector (w.map Letter.entry))) hI

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
