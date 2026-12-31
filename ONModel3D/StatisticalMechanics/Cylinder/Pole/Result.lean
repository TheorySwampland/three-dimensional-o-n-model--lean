module

public import ONModel3D.StatisticalMechanics.Cylinder.Pole.Bound
public import ONModel3D.StatisticalMechanics.Cylinder.Pole.Lower
public import ONModel3D.StatisticalMechanics.Cylinder.Pole.Upper

/-! The transverse second moment converges to the measured zero-field stiffness.
The field is the coefficient in the exponent and the spatial moment is taken along
one lattice axis. The spin amplitude and the response are those of the same phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Pole

open Filter Stiffness
open scoped Topology

/-- At every ordered point, the coefficient of the quadratic term of the transverse
kernel in the Ward normalization tends to the stiffness of the actual bulk state. -/
theorem tendsto_fieldStiffness {N : ℕ+} {i j : Fin N} {β ρ A : ℝ}
    (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (law : ResponseLaw N β ρ A) :
    Tendsto (Slab.fieldStiffness β i j) (𝓝[>] 0) (𝓝 ρ) :=
  tendsto_order.mpr ⟨fun _ => fieldStiffness_lower hN hij hβ hm law,
    fun _ => fieldStiffness_upper hN hij hβ hm law⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Pole
end
