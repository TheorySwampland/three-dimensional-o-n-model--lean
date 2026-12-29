module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Comparison.Margin.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Maximum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Covariance

/-! Every heated law with strict axial growth admits a causal magnetic
net. The vacuum, both components and the spacetime translations belong
to the given joint realization before a supporting power is selected. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Critical.Interaction QFTInfra.WightmanAxiom
open Equator.Rigid (line)
open Equator.Projection.Gevrey (windows)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Translation)

variable {S : LatticeFamily} {Q : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {η c C : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)}

theorem magnetic_growth (hS : IsRawField S) (hQ : Q ∈ family S)
    (hline : Strict (line Q) η) (hM : Reconstructs Q M W) :
    Equator.Projection.Entire.Growth W (windows (5/4)) := by
  obtain ⟨Δ,hΔ,h⟩ := short_bound hS hQ hline hM
  exact Equator.Rigid.Special.Axis.Transfer.growth_of_wick_near hM (chart hS hQ) hΔ h

theorem magnetic_system (hS : IsRawField S) (hQ : Q ∈ family S)
    (hline : Strict (line Q) η) (hM : Reconstructs Q M W)
    (hr : A.IsRegular) (ha : ∀ i, A.adjoint i = i) (hw : A.Represents W) :
    Equator.Projection.Entire.System A (windows (5/4)) :=
  Equator.Rigid.Special.Axis.MagneticNet.system hr ha hw hM.2.2.2.1
    (magnetic_growth hS hQ hline hM)

theorem magnetic_pulses (hM : Reconstructs Q M W) (hl : A.IsLocal) (hw : A.Represents W)
    (X : Equator.Projection.Entire.System A (windows (5/4))) :
    Scalar.MagneticPulses Q
      (Equator.Rigid.Special.Axis.MagneticNet.ground X hl hw hM.2.2.2.1) :=
  ⟨M,W,A,hM,hw,X.regular,X.adjoint 0,rfl,Equator.Rigid.Special.Axis.MagneticNet.pulses X⟩

theorem exists_magnetic_ground (hS : IsRawField S) (hQ : Q ∈ family S)
    (hline : Strict (line Q) η) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (G : Ground H) (T : Translation H), Scalar.MagneticPulses Q G ∧ T.Covariant G.net.alg ∧
        ∀ a, T.op a G.vacuum = G.vacuum := by
  obtain ⟨M,W,hM⟩ := family_reconstructs hS hQ
  obtain ⟨H,hE,hI,hC,A,hr,ha,hl,hw⟩ := hM.2.2.2.1.vacuum
  let := hE
  let := hI
  let := hC
  have X := magnetic_system hS hQ hline hM hr ha hw
  exact ⟨H,hE,hI,hC,_,_,magnetic_pulses hM hl hw X,
    Equator.Rigid.Special.Axis.Transfer.translation_covariant hr ha hw hM.2.2.2.1 X,
    Equator.Rigid.Special.Axis.Transfer.translation_vacuum hr ha hw hM.2.2.2.1⟩

theorem family_magnetic_ground (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) (hQ : Q ∈ family S) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (G : Ground H) (T : Translation H), Scalar.MagneticPulses Q G ∧ T.Covariant G.net.alg ∧
        ∀ a, T.op a G.vacuum = G.vacuum := by
  refine exists_magnetic_ground hS hQ (η := η) (strict ?_)
  obtain ⟨_,_,_,h⟩ := hQ
  exact h.strict hS hg hη hc hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
