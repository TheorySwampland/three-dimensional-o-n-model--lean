module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Bilinear
import Mathlib.Tactic.Ring

/-! A signed test of the multiplicative separation error. Its crossed
version has exactly zero mean for two conditionally independent
copies, before any mixing estimate is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield

open Finset PowerSeries Refine
open scoped Classical

variable {Ω B U V : Type} {s : Finset Ω} {q : Ω → ℝ}
    (b : Ω → B) (u : Ω → U) (v : Ω → V)

def defect (s : Finset Ω) (q : Ω → ℝ) (f : Ω → Direction) (x : Ω) : Direction :=
  project s q (fun z => (b z,u z,v z)) f x * project s q b f x -
    project s q (fun z => (b z,v z)) f x * project s q (fun z => (b z,u z)) f x

/-- x supplies the outside and y supplies the inside. -/
def crossed (s : Finset Ω) (q : Ω → ℝ) (f : Ω → Direction)
    (φ : B → U → V → ℝ) (x y : Ω) : Direction :=
  C (φ (b x) (u y) (v x)) * (f x * f y -
    project s q (fun z => (b z,v z)) f x * project s q (fun z => (b z,u z)) f y)

def test (s : Finset Ω) (q : Ω → ℝ) (f : Ω → Direction)
    (φ : B → U → V → ℝ) (x y : Ω) : Direction :=
  C (φ (b x) (u x) (v x)) * (f x * f y -
    project s q (fun z => (b z,v z)) f x * project s q (fun z => (b z,u z)) f x)

theorem centered (hq : ∀ x ∈ s, 0 ≤ q x) (f : Ω → Direction) (φ : B → U → V → ℝ) :
    joint s q b (crossed b u v s q f φ) = 0 := by
  let P := project s q (fun z => (b z,v z)) f
  let Q := project s q (fun z => (b z,u z)) f
  let G := fun x y => C (φ (b x) (u y) (v x))
  have h₁ := joint_pull hq b v f (fun x y => G x y * f y)
    (by intro x x' y h h'; simp only [G,h,h'])
  have h₂ := joint_pull hq b u f (fun y x => G x y * P x)
    (by intro y y' x _ h; simp only [G,h])
  have h₃ : joint s q b (fun x y => G x y * (f x * f y)) =
      joint s q b (fun x y => G x y * (P x * Q y)) := by
    calc
      _ = joint s q b (fun x y => G x y * f y * f x) := by
        congr 1; funext x y; ring
      _ = joint s q b (fun x y => G x y * P x * f y) := by
        rw [h₁]; congr 1; funext x y; unfold P; ring
      _ = joint s q b (fun y x => G x y * P x * f y) := joint_comm _ _ _ _
      _ = joint s q b (fun y x => G x y * P x * Q y) := h₂
      _ = _ := by rw [joint_comm]; simp only [mul_assoc]
  unfold crossed
  simp only [mul_sub]
  rw [joint_sub]
  exact sub_eq_zero.mpr h₃

theorem test_eq (hq : ∀ x ∈ s, 0 ≤ q x) (f : Ω → Direction) (φ : B → U → V → ℝ) :
    joint s q b (test b u v s q f φ) =
      average s q (fun x => C (φ (b x) (u x) (v x)) * defect b u v s q f x) := by
  let G := fun x => C (φ (b x) (u x) (v x))
  have h₁ := joint_project s q b (fun x => G x * f x) f
  have h₂ := average_project (b := fun z => (b z,u z,v z)) hq f
    (fun x => G x * project s q b f x) (by
      intro x y h
      obtain ⟨hb, hu, hv⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
      simp only [G, hb, hu, hv, project_const (b := b) hb s q f])
  have he : joint s q b (fun x y => G x * (f x*f y)) =
      average s q (fun x => G x *
        (project s q (fun z => (b z,u z,v z)) f x * project s q b f x)) := by
    simp only [mul_assoc] at h₁
    rw [h₁]
    convert h₂ using 1 <;> congr 1 <;> funext x <;> ring
  unfold test defect
  simp only [mul_sub]
  rw [joint_sub, joint_fst hq, he]
  simp only [average, G, mul_sub, sum_sub_distrib]

private def atKey {Y : Type} (s : Finset Ω) (q : Ω → ℝ) (f : Ω → Direction)
    (key : Ω → Y) (z : Y) : Direction := mean (s.filter fun x => key x = z) q f

theorem test_coefficient (hq : ∀ x ∈ s, 0 ≤ q x) (f : Ω → Direction) (k : ℕ) :
    ∃ φ : B → U → V → ℝ, (∀ z i j, |φ z i j| ≤ 1) ∧
      (∑ x ∈ s, q x * |coeff k (defect b u v s q f x)|) =
        coeff k (joint s q b (test b u v s q f φ)) := by
  let D (z : B) (i : U) (j : V) :=
    atKey s q f (fun x => (b x,u x,v x)) (z,i,j) * atKey s q f b z -
      atKey s q f (fun x => (b x,v x)) (z,j) * atKey s q f (fun x => (b x,u x)) (z,i)
  let φ z i j : ℝ := if 0 ≤ coeff k (D z i j) then 1 else -1
  refine ⟨φ, fun _ _ _ => by unfold φ; split <;> simp, ?_⟩
  rw [test_eq b u v hq, average, map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [coeff_C_mul, coeff_C_mul]
  change _ * |coeff k (D (b x) (u x) (v x))| =
    q x * (φ (b x) (u x) (v x) * coeff k (D (b x) (u x) (v x)))
  unfold φ
  split
  · next h => rw [abs_of_nonneg h, one_mul]
  · next h => rw [abs_of_neg (lt_of_not_ge h), neg_one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield
