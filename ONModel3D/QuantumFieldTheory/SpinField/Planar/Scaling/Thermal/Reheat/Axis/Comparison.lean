module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Calibrated
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.WordBound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Component

/-! One scalar patch in the actual heated law yields all magnetic
words in component units. The calibrated covariance and the two
bounds on point insertions come from the given thermal realization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.WightmanAxiom
open Equator.Rigid (line)
open Equator.Projection (Comparison)
open Equator.Projection.Inversion (region)
open scoped Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {B : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {η c C Δ : ℝ} {D : Set (Point 2)} {a : Point 2}

theorem word_of_comparison (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hQ : Q ∈ family S)
    (hlo : 1/2 < Δ) (hhi : Δ < 3/4) (hp : ∀ r > (0:ℝ), profile Q r = r ^ (-2*Δ))
    (hm : Reconstructs Q B W) (ha : D ∈ 𝓝 a) (hd : D ⊆ region)
    (h : Comparison W Δ (line Q 1) region D) :
    Scales Q Δ ∧ Conformal (componentKernel Q) Δ := by
  have hu := calibrated hS hg hη hc hC hQ hlo hhi hp
  have hy : 0 < line Q 1 := by
    have he := component Q zero_lt_one
    rw [hp 1 one_pos,Real.one_rpow] at he
    linarith only [he]
  have ho : OrthogonalLaw Q := by
    obtain ⟨_,_,_,hr⟩ := hQ
    exact hr.orthogonal hS
  exact word_of_realTime hS hg hη hc hC hQ hm hu hy
    (h.realTime_of_chart hm hu hy hlo hhi ha hd (wordBound hS hQ) (chart hS hQ) ho)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
