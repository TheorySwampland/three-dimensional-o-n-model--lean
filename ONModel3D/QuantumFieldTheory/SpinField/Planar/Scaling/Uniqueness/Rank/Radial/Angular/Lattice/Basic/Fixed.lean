module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Scale

/-! # A pair of fixed sheets is a packet over one point -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open Critical.Interaction MeasureTheory

theorem fixed_mem (K : Kernel 2) (Δ α : ℝ) (a b : Sheet) :
    (Double.simple (a.value K Δ) (b.value K Δ),
      fun ξ : Probe => tensor (ξ.read a) (ξ.read b)) ∈ Image K Δ α := by
  let μ := Measure.dirac ()
  let P : Packet α μ := {
    left := Track.fixed α a Unit
    right := Track.fixed α b Unit
    weight := fun _ => 1
    continuous := continuous_const
    bounded := ⟨1,fun _ => le_of_eq (abs_one)⟩
    integrable := by
      simp only [Track.fixed_fee, one_mul]
      exact integrable_const _ }
  have hv : P.value K Δ = Double.simple (a.value K Δ) (b.value K Δ) := by
    unfold Packet.value
    rw [integral_dirac]
    exact one_smul ℝ _
  have hr : P.read = fun ξ => tensor (ξ.read a) (ξ.read b) := by
    funext ξ
    unfold Packet.read
    rw [integral_dirac]
    exact one_smul ℝ _
  rw [← hv, ← hr]
  exact image_mem P K Δ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
