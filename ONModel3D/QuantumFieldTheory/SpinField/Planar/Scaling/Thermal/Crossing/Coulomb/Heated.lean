module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb.Stationary

/-! The same strict lower bound on a zero-mass realization.
Only the axial unit and a scaling law for the limiting field are
used to normalize the power. The twisted current bound supplies
the interacting fourth cumulant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Reheat (Realization componentKernel)
open Length (Band)

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}
    {Δ : ℝ}

theorem heated_of_power (h : Realization S b a z P) (hS : IsRawField S)
    (hn : ∀ g, IsQuartet g → fourthCumulant P (EuclideanSpace.single 0 1) g < 0)
    (hp : ∀ x y : Point 2, x ≠ y → pair (componentKernel P) x y = Collision.powerKernel Δ x y) :
    1/2 < Δ := by
  have hs : 0 < Real.sqrt 2 := by positivity
  obtain ⟨hc,C,hC,hw⟩ := moving_chart h hS hs
  obtain ⟨M,W,hr⟩ := h.reconstructs hS
  have hm := reconstructs_smul hr ⟨Real.sqrt 2,hs⟩
  obtain ⟨K,hk,ha⟩ := FirstZero.Ball.exists_analytic hm
  have hu := Equator.Magnetic.represents hm.1 hk
  have hd := Equator.Magnetic.analytic hm.1 hk ha
  refine strict_of_power hw hC.le hm.1 hu one_pos (fun x y hxy => ?_)
    (not_newton (moving_readings h hS) hc hd hm.1 hu ?_ 1)
  · rw [one_mul]
    exact hp x y hxy
  · intro g hg
    rw [fourthCumulant_map_smul]
    exact mul_neg_of_pos_of_neg (pow_pos hs _) (hn g hg)

theorem heated_dimension (hS : IsRawField S) (ht : Current.BoundedTwist)
    (hY : P ∈ Reheat.family S) (hs : Scales P Δ) : 1/2 < Δ := by
  have hn := Reheat.family_strict hS ht hY _
    ((PiLp.norm_single 2 (β := fun _ : Fin 2 => ℝ) 0 1).trans norm_one)
  obtain ⟨b,a,z,h⟩ := hY
  obtain ⟨_,_,_,_,_,_,hu⟩ := h.canonical hS hs
  refine heated_of_power h hS hn fun x y hxy => ?_
  exact (hu 0 0 x y hxy).trans (ite_eq_left rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb
