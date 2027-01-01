module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Project

/-! Against tests on an observed fiber the projected and unprojected formal densities coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen

open Finset WordJet PowerSeries
open WordJet.Refine (project)
open WordJet.Shield (Near project_const project_eq)
open scoped Classical

variable {Ω B : Type} [Fintype Ω] {p : Ω → ℝ} {b : Ω → B}
    {F G : Ω → Direction} {d k : ℕ} {δ η K : ℝ}

def On (b : Ω → B) {Y : Type} (g : Ω → Y) := ∀ x y, b x = b y → g x = g y

theorem dual (hp : ∀ x ∈ univ, 0 ≤ p x) {g : Ω → ℝ} (hg : On b g)
    (F : Ω → Direction) (d : ℕ) :
    (∑ x, p x * (g x * coeff d (project univ p b F x))) =
      ∑ x, p x * (g x * coeff d (F x)) := by
  refine Eq.trans ?_ (Shield.twin_right hp b (fun y => g y * coeff d (F y)))
  refine sum_congr rfl fun x _ => ?_
  rw [project_eq,map_sum]
  simp only [coeff_C_mul,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases he : b y = b x
  · rw [hg y x he,Shield.twin]
    ring
  simp only [Shield.twin,Shield.kernel,ite_eq_right he,zero_mul,mul_zero]

def Variation (p : Ω → ℝ) (b : Ω → B) (F G : Ω → Direction) (k : ℕ) (δ : ℝ) :=
  ∀ d ≤ k, ∀ g : Ω → ℝ, On b g → (∀ x, |g x| ≤ 1) →
    |(∑ x, p x * (g x * coeff d (F x))) - ∑ x, p x * (g x * coeff d (G x))| ≤ δ

theorem Variation.test (h : Variation p b F G k δ) (hp : ∀ x ∈ univ, 0 ≤ p x)
    (hf : On b F) (hd : d ≤ k) :
    ∑ x, p x * |coeff d (F x - project univ p b G x)| ≤ δ := by
  let e := fun x => coeff d (F x - project univ p b G x)
  let g := fun x => if 0 ≤ e x then (1:ℝ) else -1
  have hg : On b g := by
    intro x y he
    unfold g e
    rw [hf x y he,project_const he]
  have hb (x) : |g x| ≤ 1 := by unfold g; split <;> simp
  have ha (x) : |e x| = g x * e x := by
    unfold g
    split
    · next hx => rw [abs_of_nonneg hx,one_mul]
    · next hx => rw [abs_of_neg (lt_of_not_ge hx),neg_one_mul]
  refine le_trans ?_ ((le_abs_self _).trans (h d hd g hg hb))
  rw [← dual hp hg G d,← sum_sub_distrib]
  refine sum_le_sum fun x _ => le_of_eq ?_
  rw [← mul_sub,← mul_sub,← map_sub]
  exact congrArg (p x * ·) (ha x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen
end
