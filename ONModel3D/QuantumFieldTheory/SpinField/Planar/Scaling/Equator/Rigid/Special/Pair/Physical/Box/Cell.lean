module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Factor

/-! Read the original integer box as a union of whole physical cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Box

open Critical Filter NonGaussian Collision MeasureTheory
open QFTInfra.Foundation
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {n : ℕ → ℕ} {ε : ℝ}

open OrderedPhase.Rotation (index integral_index integrable_index)

def clipped (ν : State) (z : UnitFn) (a : Spacing) (r : ℕ) (x : Point 2) : ℝ :=
  if cell a x ∈ box r then grid ν z a x 0 else 0

theorem inside {a : Spacing} {r : ℕ} {x : Point 2} :
    cell a x ∈ box r ↔ ‖rounded a x‖ ≤ a.val*r := by
  rw [mem_box_norm,rounded,norm_sample_site,mul_le_mul_iff_right₀ a.property]

theorem clipped_integral (ν : State) (z : UnitFn) (a : Spacing) (r : ℕ) :
    Integrable (clipped ν z a r) ∧
      (∫ x, clipped ν z a r x) = a.val^3 * ((z a).val^2 * boxSum ν r) := by
  let R : OrderedPhase.Scale := ⟨a.val⁻¹,inv_pos.mpr a.property⟩
  let u : Site → ℝ := fun i => if i ∈ box r then (z a).val^2 * twoPoint ν i else 0
  have hu : ∀ i ∉ box r, u i = 0 := fun i hi => ite_eq_right hi
  have hi : clipped ν z a r = fun x => u (index R x) := by
    have hz : Collision.cell a 0 = 0 := by ext; simp [Collision.cell]
    funext x
    simp only [clipped,u,index,R,inv_inv,grid,hz,sub_zero]
    rfl
  rw [hi]
  refine ⟨integrable_index R u _ hu,?_⟩
  rw [integral_index R u _ hu,tsum_eq_sum hu,Finset.sum_congr rfl
    (show ∀ i ∈ box r, u i = (z a).val^2 * twoPoint ν i from fun _ h => ite_eq_left h),
    ← Finset.mul_sum,boxSum]
  simp only [R,inv_inv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Box
end
