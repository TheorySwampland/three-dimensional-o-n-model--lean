module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Solenoidal.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Sample
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A compact solenoidal representative of each polynomial shear.
The cubic potential has a mesh correction to give the exact centered
difference of a quadratic polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Solenoidal

open Critical Difference QFTInfra.Foundation
open Source (sampled sampled_delta)
open UniqueCFT (wardVector sqLength)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

def potential (a : ℝ) : Motion → Point 2 → Point 2
  | .dilation, x => ![-2 * x 0 * x 1, 0, x 1 * x 2]
  | .special, x =>
      ![(-2 * x 0 ^ 2 - x 2 ^ 2) * x 1 - (x 1 ^ 3 - a ^ 2 * x 1) / 3,
        0, 2 * x 0 * x 1 * x 2]

variable (a : Spacing) (m : Motion)

private theorem potential_delta (y : Point 2) (i : Fin 3) :
    let d (b k : Fin 3) := potential a.val m (y + Pi.single b a.val) k -
      potential a.val m (y - Pi.single b a.val) k
    d 1 i - (if i = 1 then ∑ k, d k k else 0) = 2 * a.val * m.shear y i := by
  have he : sqLength y = ∑ k : Fin 3, y k * y k := rfl
  cases m <;> fin_cases i <;>
    simp [potential, Motion.shear, Motion.field, Motion.axial, wardVector,
      single_dotProduct, he, Fin.sum_univ_three] <;> ring

theorem turn_potential (i : Fin 3) (x : Site) :
    turn 1 (sampled a (potential a.val m)) i x = 2 * a.val * sampled a m.shear i x := by
  have hd (b k : Fin 3) : delta b (sampled a (potential a.val m) k) x =
      potential a.val m (latticePoint a.val x + Pi.single b a.val) k -
      potential a.val m (latticePoint a.val x - Pi.single b a.val) k := by
    rw [sampled_delta, Motion.slope, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero a.property.ne')]
  simp only [turn, divergence, hd]
  exact potential_delta a m _ _

def shear (D : Finset Site) : Vector :=
  test D 1 (sampled a (potential a.val m))

theorem shear_work (D : Finset Site) (F : Vector) :
    pair D F (shear a m D) = 2 * a.val * pair D F (sampled a m.shear) := by
  rw [shear, work]
  simp only [pair, turn_potential, mul_assoc, ← Finset.mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Solenoidal
end
