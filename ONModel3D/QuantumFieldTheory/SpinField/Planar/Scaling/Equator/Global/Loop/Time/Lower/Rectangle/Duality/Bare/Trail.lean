module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Walk
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Walk

/-! A constant unloaded transfer factors through a real ordered interval. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Matrix
open Recovery.Plane.Balance.Heat.Board

variable {J S R : Type} [Fintype J] [DecidableEq J]

/-- The end legs factor out of the unloaded trail. -/
theorem trail_constant (leg : Matrix J J ℝ) (D : S → Matrix J J ℝ) (l : ℕ) (w : Fin l → S) :
    trail (fun r => (D r).map Complex.ofReal) (fun _ => (leg*legᵀ).map Complex.ofReal) l w =
      (leg * Time.interval (fun r => legᵀ * D r * leg) l w * legᵀ).map Complex.ofReal := by
  change trail (fun r => (D r).map Complex.ofRealHom)
    (fun _ => (leg*legᵀ).map Complex.ofRealHom) l w =
      (leg * Time.interval (fun r => legᵀ * D r * leg) l w * legᵀ).map Complex.ofRealHom
  induction l with
  | zero =>
    simp only [trail,Time.interval,List.ofFn_zero,List.prod_nil,Matrix.one_mul,Matrix.mul_one]
  | succ l ih =>
    rw [trail_step,ih]
    simp only [Time.interval,List.ofFn_succ,List.prod_cons,← Matrix.map_mul,mul_assoc]

/-- Real diagonal caps give the reflected end of a constant unloaded walk. -/
theorem walk_constant (leg : Matrix J J ℝ) (C : R → J → ℝ) (D : S → Matrix J J ℝ)
    {l : ℕ} (w : Chain R S l) :
    walk (fun r => (diagonal (C r)).map Complex.ofReal) (fun r => (D r).map Complex.ofReal)
      (fun _ => (leg*legᵀ).map Complex.ofReal) w =
    ((diagonal (C w.1)*leg) * Time.interval (fun r => legᵀ * D r * leg) l w.2.1 *
      (diagonal (C w.2.2)*leg)ᵀ).map Complex.ofReal := by
  rw [walk,trail_constant]
  change (diagonal (C w.1)).map Complex.ofRealHom *
      (leg * Time.interval (fun r => legᵀ * D r * leg) l w.2.1 * legᵀ).map Complex.ofRealHom *
      (diagonal (C w.2.2)).map Complex.ofRealHom =
    ((diagonal (C w.1)*leg) * Time.interval (fun r => legᵀ * D r * leg) l w.2.1 *
      (diagonal (C w.2.2)*leg)ᵀ).map Complex.ofRealHom
  simp only [transpose_mul,diagonal_transpose,← Matrix.map_mul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
