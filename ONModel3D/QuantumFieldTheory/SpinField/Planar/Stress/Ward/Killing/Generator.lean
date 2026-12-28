module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Killing.Linear

/-!
# Recovering the rotation and special conformal parameter
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single.Killing

open QFTInfra.Foundation QFTInfra.CFT
open scoped ContDiff


variable {V : Point 2 → Point 2} {P : (Point 2 → Point 2) → Prop}

def skew (V : Point 2 → Point 2) : Matrix3 :=
  jac V 0 1 0 • (-Motion.J 0 1) + jac V 0 2 0 • (-Motion.J 0 2) +
    jac V 0 2 1 • (-Motion.J 1 2)

theorem jac_origin (hk : Killing V) (a b : Fin 3) :
    (rate V 0 • (1 : Matrix3) + skew V) a b = jac V 0 a b := by
  have he := equation hk a b 0
  fin_cases a <;> fin_cases b <;>
    norm_num [skew,rate,slot,delta,Motion.J,Matrix.one_apply,Matrix.single_apply] at he ⊢ <;>
    linarith only [he]

theorem skew_realized (V : Point 2 → Point 2)
    (ha : ∀ U V, P U → P V → P (U+V)) (hs : ∀ (r : ℝ) U, P U → P (r • U))
    (hr : ∀ a b, P (rotateField a b)) :
    Realizes P 0 (skew V) 0 := by
  have h (i j : Fin 3) := Realizes.scale hs (jac V 0 j i)
    (Realizes.rotation i j (hr i j))
  simpa only [skew, smul_zero, add_zero] using
    Realizes.add ha (Realizes.add ha (h 0 1) (h 0 2)) (h 1 2)

theorem special_realized (w : Point 2)
    (ha : ∀ U V, P U → P V → P (U+V)) (hs : ∀ (r : ℝ) U, P U → P (r • U))
    (hk : ∀ j, P (fun x => specialField x j)) : Realizes P 0 0 w := by
  have h (i : Fin 3) := Realizes.scale hs (w i / 2) (Realizes.special i (hk i))
  have he : (w 0 / 2) • ((2:ℝ) • axis 0) + (w 1 / 2) • ((2:ℝ) • axis 1) +
      (w 2 / 2) • ((2:ℝ) • axis 2) = w := by
    funext i
    fin_cases i <;> norm_num [axis,Pi.single_apply]
  simpa only [smul_zero,add_zero,he] using Realizes.add ha (Realizes.add ha (h 0) (h 1)) (h 2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single.Killing
end
