module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Acceleration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Window

/-!
# Relative coordinates in a moving net window

Positions are measured in net units. The window coordinate uses a
further factor `k`. A rotation about the global origin therefore
contributes to both the center translation and the angular slot.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory
namespace Variation

def locate (x : Point 2) (X : Motion) : Motion := (velocity X x, X.2)

theorem local_value (x : Point 2) (X : Motion) (a : Label) :
    value (globalProbe x a) X = value (locate x X) (probe a) := by
  simp only [globalProbe, value, locate, velocity, moment, sub_zero,
    add_dotProduct]
  rw [dotProduct_comm X.1, dotProduct_comm X.2 (probe a).2,
    dotProduct_comm ((probe a).1 ⨯₃ x), triple_product_permutation,
    dotProduct_comm (x ⨯₃ X.2)]
  ring

/-- The velocity of the relative coordinate under a local rigid motion. -/
def shift (k : ℝ) (y : Point 2) : Motion →ₗ[ℝ] Point 2 where
  toFun X := -(k • X.1 + y ⨯₃ X.2)
  map_add' X Y := by
    simp only [Prod.fst_add, Prod.snd_add, smul_add, map_add]
    abel
  map_smul' c X := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_neg, RingHom.id_apply, smul_add]
    rw [smul_comm k c]

def speed (k : ℝ) (x : Point 2) (X : Motion) (y : Point 2) : Point 2 :=
  shift k y (locate x X)

theorem speed_basis (k : ℝ) (x : Point 2) (X : Motion) (y : Point 2) :
    speed k x X y =
      ∑ a, value (globalProbe x a) X • Grid.Window.velocity k a y := by
  rw [speed, ← basis_sum (locate x X), map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul, local_value]; rfl

theorem speed_eq (k : ℝ) (x : Point 2) (X : Motion) (y : Point 2) :
    speed k x X y = -(k • velocity X x + y ⨯₃ X.2) := rfl

theorem velocity_bracket (x : Point 2) (X Y : Motion) :
    velocity (bracket X Y) x = X.2 ⨯₃ velocity Y x - Y.2 ⨯₃ velocity X x := by
  simp only [velocity, bracket, map_add, leibniz_cross x X.2 Y.2]
  rw [← cross_anticomm Y.2 (x ⨯₃ X.2)]
  abel

theorem speed_bracket (k : ℝ) (x : Point 2) (X Y : Motion) (y : Point 2) :
    -(speed k x Y y ⨯₃ X.2) - -(speed k x X y ⨯₃ Y.2) =
      speed k x (bracket X Y) y := by
  rw [speed_eq, speed_eq, speed_eq, velocity_bracket]
  simp only [bracket, map_neg, LinearMap.neg_apply,
    map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_sub, neg_neg]
  rw [leibniz_cross y X.2 Y.2, ← cross_anticomm X.2 (velocity Y x),
    ← cross_anticomm Y.2 (velocity X x), ← cross_anticomm X.2 (y ⨯₃ Y.2)]
  simp only [smul_neg]
  abel

end Variation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
