module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Sequence

/-! Private randomization of an input word, allowing zero probabilities away from the updated site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction

open Finset
open Radial.Magnetic.Word.Random (Kernel)
open UniqueCFT.Report (Law)
open scoped Classical

variable {X Y Z W : Type} [Fintype X] [Fintype Y]

def apply (K : Kernel W X) (w : W) (f : X → ℝ) := ∑ x, K.mass w x * f x

theorem apply_bound (K : Kernel W X) (w : W) {f : X → ℝ}
    (h : ∀ x, |f x| ≤ 1) : |apply K w f| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans_eq (K.one w))
  intro x _
  rw [abs_mul,abs_of_nonneg (K.nonneg ..)]
  exact mul_le_of_le_one_right (K.nonneg ..) (h x)

theorem mean_bound (p : Law X) {f : X → ℝ} (h : ∀ x, |f x| ≤ 1) :
    |p.mean f| ≤ 1 :=
  apply_bound (⟨fun _ => p.mass,fun _ _ => (p.positive _).le,fun _ => p.total⟩ :
    Kernel Unit X) () h

theorem apply_comm (K : Kernel W X) (w : W) (Q : Kernel Z Y) (z : Z) (f : X → Y → ℝ) :
    apply K w (fun x => apply Q z (f x)) =
      apply Q z (fun y => apply K w fun x => f x y) := by
  simp only [apply,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem apply_mean (K : Kernel W X) (w : W) (p : Law Y) (f : X → Y → ℝ) :
    apply K w (fun x => p.mean (f x)) =
      p.mean (fun y => apply K w fun x => f x y) := by
  simp only [apply,Law.mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

def bind (K : Kernel W X) (Q : Kernel X Y) : Kernel W Y where
  mass w y := ∑ x, K.mass w x * Q.mass x y
  nonneg _ _ := sum_nonneg fun _ _ => mul_nonneg (K.nonneg ..) (Q.nonneg ..)
  one w := by rw [sum_comm]; simp only [← mul_sum,Q.one,mul_one,K.one]

theorem apply_bind (K : Kernel W X) (Q : Kernel X Y) (w : W) (f : Y → ℝ) :
    apply (bind K Q) w f = apply K w (fun x => apply Q x f) := by
  simp only [apply,bind,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

def push (K : Kernel W X) (f : X → Y) : Kernel W Y where
  mass w y := ∑ x, K.mass w x * if f x = y then 1 else 0
  nonneg _ _ := sum_nonneg fun _ _ => mul_nonneg (K.nonneg ..) (by split <;> simp)
  one w := by rw [sum_comm]; simp [K.one]

theorem apply_push (K : Kernel W X) (w : W) (f : X → Y) (g : Y → ℝ) :
    apply (push K f) w g = apply K w (g ∘ f) := by
  simp only [apply,push,sum_mul,mul_assoc]
  rw [sum_comm]
  simp

def point (x : X) : Kernel W X where
  mass _ y := if x = y then 1 else 0
  nonneg _ _ := by split <;> simp
  one _ := by simp

theorem apply_point (x : X) (w : W) (f : X → ℝ) : apply (point x) w f = f x := by
  simp [apply,point]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction
end
