module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Gram.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Smooth
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Parity

/-! The pair observable has a continuous Cartesian derivative and is
invariant under simultaneous local sign changes of the two angles. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response

open StatisticalMechanics.PhaseDiagram XY
open Endpoint.Fold (signal second sign_of_square)

variable {I : Type}

theorem Smooth.pair (G : ℝ) (i j : I) : Smooth (Response.pair G i j) := by
  have h (a : I) := (Smooth.const (I := I) 1).sub (((Smooth.coord a).pow 2).const_mul 2)
  have hd : Continuous (fun u : I → Circle => u i / u j) := by fun_prop
  have hc : Smooth (I := I) (fun u _ => re ((u i / u j) ^ 2) / 2) :=
    Smooth.alpha ((continuous_re.comp
      (hd.pow 2)).div_const 2)
  have ha : Smooth (I := I) (fun u _ => 2 * re (u i / u j)) :=
    Smooth.alpha (continuous_const.mul (continuous_re.comp
      hd))
  have hs := (ha.mul (Smooth.coord i)).mul (Smooth.coord j)
  exact ((((h i).mul (h j)).add hc).sub (hs.const_mul (2 * G))).add (Smooth.const (G ^ 2))

theorem Gram.pair_sign (G : ℝ) (i j : I) (r : I → ℝ) (s : I → Circle)
    (hs : s ^ 2 = 1) (z : Sample I) :
    pair G i j ((s,s) * z).1 (second r ((s,s) * z)) = pair G i j z.1 (second r z) := by
  have h (a : I) : s a = 1 ∨ s a = -1 := sign_of_square (congrFun hs a)
  have hneg (w : Circle) : re (-w) = -re w := by simp [re]
  have hneg' (w : Circle) : im (-w) = -im w := by simp [im]
  rcases h i with hi | hi <;> rcases h j with hj | hj <;>
    simp [pair, signal, second, hi, hj, neg_div, div_neg, hneg, hneg']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response
