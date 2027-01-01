module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On two independent copies a common scalar mode has identically zero antisymmetric product. The two remaining terms use only the first absolute moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge

open Finset Real WordJet PowerSeries TreeJet
open WordJet.Refine (wedge)
open scoped Classical

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
    {Q : Model Ω} {T : Kernel Ω J} {P : Kernel Ω I}
    {k n j : ℕ} {r δ M K χ η : ℝ} {u v : Direction}
    {f g : I → Direction}

variable (Q P)

theorem fare_replace (f g : I → Direction) :
    Q.fare P k r g ≤ Q.fare P k r f + Q.fare P k r (f-g) := by
  rw [Model.fare,Model.fare,Model.fare,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_add,Pi.sub_apply]
  refine mul_le_mul_of_nonneg_left ?_ (Q.charge_nonneg ..)
  refine le_trans ?_ (map_sub_le_add (testNorm k r) (f i) (f i-g i))
  rw [sub_sub_cancel]

theorem compare (f g u v : I → Direction) :
    area Q P k r f g ≤ area Q P k r u v +
      2*(Q.fare P k r (f-u)*Q.fare P k r g + Q.fare P k r u*Q.fare P k r (g-v)) := by
  let p := Q.charge P
  let N := testNorm k r
  let d (x y : I → Direction) (i j : I) := N (x i)*N (y j)
  have he (x y : I → Direction) : both p (d x y) = Q.fare P k r x*Q.fare P k r y :=
    both_tensor p _ _
  let a (i j : I) := N (wedge u v i j)
  have h (i j : I) :
      N (wedge f g i j) ≤ a i j + ((d (f-u) g i j + d g (f-u) i j) +
        (d u (g-v) i j + d (g-v) u i j)) := by
    rw [show wedge f g i j = wedge u v i j +
      (((f-u) i*g j-g i*(f-u) j) + (u i*(g-v) j-(g-v) i*u j)) by
        simp only [wedge,Pi.sub_apply]; ring]
    exact (map_add_le_add ..).trans (add_le_add le_rfl ((map_add_le_add ..).trans
      (add_le_add ((map_sub_le_add ..).trans (add_le_add
        (map_mul_le_mul ..) (map_mul_le_mul ..)))
        ((map_sub_le_add ..).trans (add_le_add (map_mul_le_mul ..) (map_mul_le_mul ..))))))
  refine (both_mono (Q.charge_nonneg P) h).trans_eq ?_
  rw [both_add,both_add,both_add,both_add,he,he,he,he]
  change area Q P k r u v + _ = _
  ring

theorem scalar_zero (p : I → ℝ) (b c : Direction) (k : ℕ) (r : ℝ) :
    area Q P k r (fun i => C (p i)*b) (fun i => C (p i)*c) = 0 := by
  have h (i j) : wedge (fun i => C (p i)*b) (fun i => C (p i)*c) i j = 0 := by
    rw [wedge]
    ring
  simp only [area,both,h,map_zero,mul_zero,sum_const_zero]

variable {Q P}

theorem collapse {G : I → ℝ} {b c : Direction}
    (hf : Q.fare P k r f ≤ M) (hg : Q.fare P k r g ≤ M)
    (hb : Q.fare P k r (f - fun i => C (G i)*b) ≤ η)
    (hc : Q.fare P k r (g - fun i => C (G i)*c) ≤ η) :
    area Q P k r f g ≤ 2*(η*M + (M+η)*η) := by
  let u := fun i => C (G i)*b
  let v := fun i => C (G i)*c
  have hu := (fare_replace Q P f u).trans (add_le_add hf hb)
  have hM := (Q.fare_nonneg ..).trans hg
  have hη := (Q.fare_nonneg ..).trans hc
  refine (compare Q P f g u v).trans ?_
  rw [scalar_zero,zero_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hb hg (Q.fare_nonneg ..) hη)
    (mul_le_mul hu hc (Q.fare_nonneg ..) (add_nonneg hM hη))) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge
end
