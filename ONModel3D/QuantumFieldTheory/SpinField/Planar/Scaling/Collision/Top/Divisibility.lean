module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Divisibility.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Polar.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Power

/-! Divisibility at the top charge in kelvin/top.md. Constancy is
required only on positive labels selected by x. Both negative labels
can lie outside their image. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top

open Stable
open List (replicate)

variable {I J : Type} [Fintype J] {F : Data I}

/-- At a fixed positive label, all directional coefficients of order at
least three along a zero-sum direction vanish. -/
theorem divisible (hs : Symmetric F) (hh : HalfPlane (fun _ => True) F)
    (x : J → I) {d : ℕ} {p l : I} {b : ℝ} (hb : 0 < b)
    (hc : ∀ u : Fin d → J, F (List.ofFn (x ∘ u)) (replicate d p) = (b : ℂ))
    (y : J) (g : J → ℝ) (hg : ∑ i, g i = 0) {j : ℕ} (hj : 3 ≤ j) (hjd : j ≤ d+1) :
    eval F x (fun i => (g i : ℂ)) (replicate (d+1-j) (x y)) (l :: replicate d p) j = 0 :=
  difference_zero hs x hb hc
    (fun c he => eval_positive hs hh x c he (replicate d p) l List.length_replicate.symm)
    y g hg hj hjd

/-- The three-label version used for the ordinary and marked moments. -/
theorem divides (hs : Symmetric F) (hh : HalfPlane (fun _ => True) F)
    {x y z : I} {d : ℕ} {p l : I} {b : ℝ} (hb : 0 < b)
    (hc : ∀ u : Fin d → Fin 3, F (List.ofFn (![x,y,z] ∘ u)) (replicate d p) = (b : ℂ)) :
    Divides F (l :: replicate d p) x y z d :=
  fun g hg _ hj hjd => divisible hs hh ![x,y,z] (l := l) hb hc 1 g hg hj hjd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top
