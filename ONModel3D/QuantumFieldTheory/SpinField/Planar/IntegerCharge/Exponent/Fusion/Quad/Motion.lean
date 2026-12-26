module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Symmetry

/-! Injective motions preserve the zero extension on each same-sign
diagonal. At four distinct points the spin word supplies the exact
dilation factor and invariance under rigid motions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad

open Critical Scaling Scaling.Collision QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationPointEquiv)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
  {x y u v : Point 2}

private theorem transport (h : Data ν S z μ Δ α) (hc : Cross x y u v)
    (f : Point 2 → Point 2) (hf : Function.Injective f) (a : ℝ)
    (he : ([x,y] ++ [u,v]).Nodup →
      Spot.list ν z ([x,y].map f) ([u,v].map f) = a * Spot.list ν z [x,y] [u,v]) :
    F ν z (f x) (f y) (f u) (f v) = a * F ν z x y u v := by
  by_cases hd : x = y ∨ u = v
  · simp only [F,hf.eq_iff,hd,ite_true,mul_zero]
  obtain ⟨hx,hu⟩ := not_or.mp hd
  have hc' : Cross (f x) (f y) (f u) (f v) := by simpa only [Cross,ne_eq,hf.eq_iff] using hc
  rw [exact_list h hc' (hf.ne hx) (hf.ne hu),exact_list h hc hx hu]
  exact he (hc.nodup hx hu)

theorem scale (h : Data ν S z μ Δ α) (hc : Cross x y u v) (t : ℝ) (ht : 0 < t) :
    F ν z (t • x) (t • y) (t • u) (t • v) = t ^ (-4*Δ) * F ν z x y u v := by
  refine transport h hc (fun w => t • w) (smul_right_injective _ ht.ne') _ ?_
  intro hd
  have he : (t ^ (-Δ)) ^ (4 : ℕ) = t ^ (-4*Δ) := by
    rw [← Real.rpow_mul_natCast ht.le]
    congr 1
    push_cast
    ring
  rw [← he]
  exact Spot.list_scale h.toInput ⟨t,ht⟩ hd

theorem motion (h : Data ν S z μ Δ α) (hc : Cross x y u v)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (b : Point 2) :
    F ν z (Q.mulVec x + b) (Q.mulVec y + b) (Q.mulVec u + b) (Q.mulVec v + b) =
      F ν z x y u v := by
  have hf : Function.Injective (fun w : Point 2 => Q.mulVec w + b) :=
    (add_left_injective b).comp (rotationPointEquiv Q hQ).injective
  refine (transport h hc _ hf 1 ?_).trans (one_mul _)
  intro hd
  rw [one_mul]
  exact Spot.list_motion h.toInput hQ b hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad
