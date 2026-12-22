module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Lattice
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! A continuous character of the product of circles reads only finitely
many sites. Hence the free-box comparison applies directly to the original
character, with no support assumption on its presentation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole

open Filter StatisticalMechanics.PhaseDiagram Bridge.Arm
open scoped Topology

/-- On the kernel of a finite projection, all powers have image in one
small arc. The only such subgroup of the circle is trivial. -/
theorem local_charge (p : XY.Charge Site) : LocalCharge p := by
  have h : p ⁻¹' Circle.centeredArc (Real.pi / 2) ∈ 𝓝 (1 : Site → Circle) := by
    apply (map_continuous p).continuousAt.preimage_mem_nhds
    rw [map_one]
    simpa using Circle.hasBasis_centeredArc_div_two_pow.mem_of_mem (i := 0) trivial
  rw [nhds_pi, Filter.mem_pi'] at h
  obtain ⟨I, t, ht, hsub⟩ := h
  filter_upwards [eventually_ge_atTop I] with Λ hΛ z w hw
  apply div_eq_one.mp
  rw [← map_div]
  apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
  intro n _
  rw [← map_pow]
  apply hsub
  intro x hx
  rw [Pi.pow_apply, Pi.div_apply, hw x (hΛ hx), div_self', one_pow]
  exact mem_of_mem_nhds (ht x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole
end
