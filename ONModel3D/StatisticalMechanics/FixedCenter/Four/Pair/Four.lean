module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pair.Two

/-! A marked transverse leg can stop at any of the other three
labels. The derivative of the product adds the three contributions even
when some or all of their sites are equal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pair

open Function Stiffness
open Wick (mass through)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {a b : Fin N}
  {J : V → V → ℝ} {h : V → SpinSpace N} {f g : (V → SpinSpace N) → ℝ}
  {d e : V → (V → SpinSpace N) → ℝ}

omit [Fintype V] in
theorem Flat.triple (hb : Flat b f) (j k l : V) :
    Derivative b (fun y => f y * y j b * y k b * y l b)
      (fun i y => delta i j * (f y * y k b * y l b) +
        delta i k * (f y * y j b * y l b) + delta i l * (f y * y j b * y k b)) := by
  have h := ((hb.leg j).mul (derive_axis k b)).mul (derive_axis l b)
  intro i y
  refine (h i y).congr_deriv ?_
  unfold delta
  ring

omit [DecidableEq V] in
theorem continuous_pair (hf : Continuous f) (j k : V) (b : Fin N) :
    Continuous fun y => f y * y j b * y k b :=
  (hf.mul (smooth j b).continuous).mul (smooth k b).continuous

theorem through_linear {F G H : (V → SpinSpace N) → ℝ}
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H)
    (x y z : ℝ) (i j : V) (r : V → ℝ) :
    through J h (fun s => x * F s + y * G s + z * H s) i j r =
      x * through J h F i j r + y * through J h G i j r + z * through J h H i j r := by
  have hc : Continuous fun s => x * F s + y * G s := (hF.const_mul _).add (hG.const_mul _)
  rw [through_add hc (hH.const_mul z), through_add (hF.const_mul x) (hG.const_mul y),
    through_const_mul hF, through_const_mul hG, through_const_mul hH]

theorem four (hJ : ∀ x y, J x y = J y x) (hf : ContDiff ℝ 1 f) (hb : Flat b f)
    (hB : ∀ x, h x b = 0) (i j k l : V) (r : V → ℝ) :
    mass J h (fun y => f y * y i b * y j b * y k b * y l b) r =
      through J h (fun y => f y * y k b * y l b) i j r +
      through J h (fun y => f y * y j b * y l b) i k r +
      through J h (fun y => f y * y j b * y k b) i l r := by
  have he : (fun y => f y * y i b * y j b * y k b * y l b) =
      fun y => f y * y j b * y k b * y l b * y i b := funext fun _ => by ring
  have hd := ((hf.mul (smooth j b)).mul (smooth k b)).mul (smooth l b)
  rw [he, leg hJ hd (hb.triple j k l)]
  have h1 := continuous_pair hf.continuous k l b
  have h2 := continuous_pair hf.continuous j l b
  have h3 := continuous_pair hf.continuous j k b
  simp only [hB, zero_mul, add_zero, through_linear h1 h2 h3, Finset.sum_add_distrib]
  simp [delta, ite_mul]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pair
end
