module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Tilt
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Star
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Orthogonal
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Slice
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Spin

/-!
# Returning the two signed coordinates to circle angles

Each representative carries one independent sign. The induced profile
has the prescribed real parts and the corresponding signed imaginary
parts. A vertical field is exactly a star with angle `quarter`.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored

open Critical.AxialComparison StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge MeasureTheory Filter
open LayerBridge.Twist (graphWeight fixAngles quarter re_div_quarter)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open NonGaussian.Residence (re_point)
open NonGaussian.Harmonic.Magnetic (im_point)

/-- Reflect across the real axis for a negative sign. -/
def reflect (b : Bool) (z : Circle) : Circle := if b then z else z⁻¹

theorem re_reflect (b : Bool) (z : Circle) : XY.re (reflect b z) = XY.re z := by
  cases b <;> simp [reflect, XY.re]

theorem im_reflect (b : Bool) (z : Circle) : XY.im (reflect b z) = XY.im z * sign b := by
  cases b <;> simp [reflect, XY.im, sign]

theorem reflect_twice (b : Bool) (z : Circle) : reflect b (reflect b z) = z := by
  cases b <;> simp [reflect]

def positive (z : Circle) : Circle := if 0 ≤ XY.im z then z else z⁻¹

theorem re_positive (z : Circle) : XY.re (positive z) = XY.re z := by
  unfold positive
  split <;> simp [XY.re]

theorem im_positive (z : Circle) : XY.im (positive z) = |XY.im z| := by
  unfold positive
  split
  · exact (abs_of_nonneg (by assumption)).symm
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h)]
    simp [XY.im]

variable {V E : Type}

def orient (q : V → V) (a : V → Circle) (r : V → Bool) (i : V) : Circle :=
  reflect (r (q i)) (positive (a i))

theorem orient_one (q : V → V) (r : V → Bool) : orient q 1 r = 1 := by
  funext i
  simp [orient, positive, reflect]

theorem re_orient (q : V → V) (a : V → Circle) (r : V → Bool) :
    XY.re ∘ orient q a r = XY.re ∘ a := by
  funext i
  exact (re_reflect _ _).trans (re_positive _)

theorem im_orient (q : V → V) (a : V → Circle) (r : V → Bool) :
    XY.im ∘ orient q a r = labels q (fun i => |XY.im (a i)|) r := by
  funext i
  simp only [orient, Function.comp_apply, im_reflect, im_positive, labels]

variable [Fintype V] [DecidableEq V] [Fintype E]
    (S T : Finset V) (x y : E → V) (J : E → ℝ)

def tilted (a : V → Circle) (t : ℝ) : ℝ :=
  ∫ z, graphWeight x y J (fixAngles S a z) *
    Twist.star T id t (fun _ => quarter) z ∂XY.product V

omit [Fintype V] in
theorem plane_eq (a : V → Circle) (t : ℝ) (η : V → Spin 2) :
    plane S x y T J (XY.re ∘ a) (XY.im ∘ a) t (planarCoords η) =
      graphWeight x y J (fixAngles S a (XY.points V η)) *
        Twist.star T id t (fun _ => quarter) (XY.points V η) := by
  have h0 (i) : XY.re (fixAngles S a (XY.points V η) i) =
      fix S (XY.re ∘ a) (planarCoords η).1 i := by
    by_cases hi : i ∈ S
    · simp [fixAngles, fix, hi]
    · simp only [fixAngles, fix, ite_eq_right hi]
      exact re_point (η i)
  have h1 (i) : XY.im (fixAngles S a (XY.points V η) i) =
      fix S (XY.im ∘ a) (planarCoords η).2 i := by
    by_cases hi : i ∈ S
    · simp [fixAngles, fix, hi]
    · simp only [fixAngles, fix, ite_eq_right hi]
      exact im_point (η i)
  have h2 (i) : XY.im (XY.points V η i) = (planarCoords η).2 i := im_point (η i)
  simp only [Twist.star, re_div_quarter, h2]
  simp only [plane, graphWeight, XY.real_div, h0, h1, mul_add, Finset.sum_add_distrib,
    Real.exp_add, interaction, mul_assoc]

theorem tilted_eq (a : V → Circle) (t : ℝ) :
    tilted S T x y J a t =
      ∫ η, plane S x y T J (XY.re ∘ a) (XY.im ∘ a) t (planarCoords η) ∂spinProduct 2 V := by
  rw [tilted, ← (XY.points_preserving V).integral_comp
    (XY.points V).isClosedEmbedding.measurableEmbedding]
  exact integral_congr_ae (.of_forall fun η => (plane_eq S T x y J a t η).symm)

theorem sum_tilted (q : V → V) (a : V → Circle) (t : ℝ) :
    (∑ r, tilted S T x y J (orient q a r) t) =
      total x y J S T q (XY.re ∘ a) (fun i => |XY.im (a i)|) t := by
  simp only [tilted_eq, re_orient, im_orient, total]

theorem total_one (q : V → V) (t : ℝ) :
    total x y J S T q 1 0 t =
      (Fintype.card (V → Bool) : ℝ) * tilted S T x y J 1 t := by
  have hre : XY.re ∘ (1 : V → Circle) = 1 := by funext i; simp [XY.re]
  have him : (fun i => |XY.im ((1 : V → Circle) i)|) = 0 := by funext i; simp [XY.im]
  simpa only [orient_one, hre, him, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (sum_tilted S T x y J q 1 t).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored
end
