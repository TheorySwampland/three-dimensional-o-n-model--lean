module

public import UniqueCFT.Conformal.Modular.Inclusion.Kinematics
public import UniqueCFT.Conformal.Modular.Table.Translation
import Mathlib.Tactic.Ring

/-! The Weyl action and modular kinematics from the exact physical shear. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear

open Set
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion
open UniqueCFT.Modular.Table (translation translate_eq)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Translation H)

local notation "move" => translation T

private theorem move_add (p q : Point) : move (p+q) = move p * move q := by
  apply LinearIsometryEquiv.ext
  intro x
  change T.op (p+q) x = (T.op p * T.op q) x
  rw [T.add]

private theorem move_covariant (V : Motion H) (f : Point → Point)
    (h : ∀ p x, V (T.op p x) = T.op (f p) (V x)) (p : Point) :
    V * move p = move (f p) * V :=
  LinearIsometryEquiv.ext (h p)

private def weyl (Q : ℝ → Motion H) (hq : ∀ b c, Q (b+c) = Q b * Q c)
    (hqT : ∀ b p x, Q b (T.op p x) = T.op (weylMove 0 b p) (Q b x)) : Weyl (Motion H) where
  vertical := {
    atTime := fun c => move (0,0,c)
    add c d := by
      have hp : (0,0,c) + ((0,0,d) : Point) = (0,0,c+d) := by ext <;> simp
      rw [← move_add, hp] }
  op a b := move (0,a,a*b) * Q b
  product a b d e := by
    have hp : (0,a,a*b) + weylMove 0 b (0,d,d*e) =
        (0,0,b*d-a*e) + (0,a+d,(a+d)*(b+e)) := by
      ext <;> simp [weylMove, nullMove]
      ring
    calc
      (move (0,a,a*b) * Q b) * (move (0,d,d*e) * Q e) =
          move ((0,a,a*b) + weylMove 0 b (0,d,d*e)) * Q (b+e) := by
        rw [mul_assoc (move (0,a,a*b)), ← mul_assoc (Q b), move_covariant T _ _ (hqT b),
          mul_assoc (move (weylMove 0 b (0,d,d*e))), ← hq, ← mul_assoc, ← move_add]
      _ = _ := by rw [hp, move_add, mul_assoc]
  central a b c := by
    have hQ : Commute (Q b) (move (0,0,c)) := by
      show Q b * move (0,0,c) = _
      rw [move_covariant T _ _ (hqT b)]
      have hp : weylMove 0 b (0,0,c) = (0,0,c) := by simp [weylMove, nullMove]
      rw [hp]
    have hmove : Commute (move (0,a,a*b)) (move (0,0,c)) := by
      show move (0,a,a*b) * move (0,0,c) = _
      rw [← move_add, ← move_add, add_comm]
    exact hmove.mul_left hQ

variable [CompleteSpace H] (G : Ground H)

local notation "B" => fun r => boostAt G.vacuum (G.net.cut 0) r

/-- Assemble wedge kinematics from the exact physical shear and the geometric
actions of the original modular boost and reflection. -/
theorem kinematics (ht : T.Covariant G.net.alg) (hv : ∀ p, T.op p G.vacuum = G.vacuum)
    (hb : ∀ r, 0 < r → ∀ p x, B r (T.op p x) = T.op (boost r p) (B r x))
    (Q : ℝ → Motion H) (hq : ∀ b c, Q (b+c) = Q b * Q c)
    (hqΩ : ∀ b, Q b G.vacuum = G.vacuum)
    (hqT : ∀ b p x, Q b (T.op p x) = T.op (weylMove 0 b p) (Q b x))
    (hqG : ∀ b U, IsOpen U → conjugate (Q b) (G.net.alg U) = G.net.alg (weylMove 0 b '' U))
    (hqB : ∀ r, 0 < r → ∀ b, B r * Q b = Q (r*b) * B r)
    (hbG : ∀ r, 0 < r → ∀ U, IsOpen U → conjugate (B r) (G.net.alg U) = G.net.alg (boost r '' U))
    (hmG : ∀ U, IsOpen U → (mirror G.base).image (G.net.alg U) = G.net.alg (reflect ⁻¹' U)) :
    Nonempty (Kinematics G) := by
  let Y := weyl T Q hq hqT
  refine ⟨{ weyl := Y
            vacuum_weyl := ?_
            vacuum_vertical := fun c => hv (0,0,c)
            weyl_image := ?_
            vertical_image := ?_
            boost_image := hbG
            boost_weyl := ?_
            boost_vertical := ?_
            mirror_image := hmG }⟩
  · intro a b
    change T.op (0,a,a*b) (Q b G.vacuum) = G.vacuum
    rw [hqΩ, hv]
  · intro a b O ho
    change conjugate (move (0,a,a*b) * Q b) (G.net.alg O) = _
    rw [conjugate_mul, hqG b O ho, translate_eq ht, image_image]
    have hp (p : Point) : weylMove 0 b p + (0,a,a*b) = weylMove a b p := by
      ext <;> simp [weylMove, nullMove]
      ring
    simp only [hp]
  · intro c O _
    change conjugate (move (0,0,c)) (G.net.alg O) = _
    rw [translate_eq ht]
    have hp (p : Point) : p + (0,0,c) = nullMove 0 0 c p := by
      ext <;> simp [nullMove]
    simp only [hp]
  · intro r hr a b
    change B r * (move (0,a,a*b) * Q b) = (move (0,a,a*(r*b)) * Q (r*b)) * B r
    rw [← mul_assoc, move_covariant T _ _ (hb r hr), mul_assoc, hqB r hr, ← mul_assoc]
    have hp : boost r (0,a,a*b) = (0,a,a*(r*b)) := by
      ext <;> simp [boost]
      ring
    rw [hp]
  · intro r hr c
    change B r * move (0,0,c) = move (0,0,r*c) * B r
    rw [move_covariant T _ _ (hb r hr)]
    have hp : boost r (0,0,c) = (0,0,r*c) := by simp [boost]
    rw [hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear
