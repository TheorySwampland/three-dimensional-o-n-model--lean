module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Upgrade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Input

/-! A shared cylinder probe compares a true prefix and the density on the fine sampling space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen

open Finset WordJet PowerSeries
open WordJet.Refine (project)
open WordJet.Shield (Near project_const project_eq)
open scoped Classical

variable {Ω B : Type} [Fintype Ω] {p : Ω → ℝ} {b : Ω → B}
    {F G : Ω → Direction} {d k : ℕ} {δ η K : ℝ}

open Critical Reference
open Magnetic.Word.Survey (Sheet LocalDensity Projects innerSheet)
variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {q : Letters A}
    {U : Reference.Expansion ℕ A X} {s N r : ℕ} {x : X}
    {W : Sheet N A → Direction} {P : ↥(box N) → Sheet N A → Direction}
    {f : Ω → Sheet N A} {ε t : ℝ}

def Tied (p : Ω → ℝ) (b : Ω → B) (F : Ω → Direction) (f : Ω → Sheet N A)
    (q : Letters A) (U : Reference.Expansion ℕ A X) (s : ℕ) (x : X) (k : ℕ) (δ : ℝ) :=
  ∀ d ≤ k, ∀ g : Ω → ℝ, On b g → (∀ y, |g y| ≤ 1) →
    ∃ h : (↥(box (2*N)) → A) → ℝ, (∀ y, |h y| ≤ 1) ∧
      |(∑ y, p y * (g y * coeff d (F y))) -
        ∑ y, h y * U (box (2*N)) y s d (fun _ => x)| ≤ δ ∧
      ∀ w : Sheet N A → ℝ, (∑ y, p y * (g y * w (f y))) =
        ∑ y, entries q (box (4*N)) y * h (innerSheet N y) * w y

theorem Tied.variation (h : Tied p b F f q U s x k δ)
    (hl : LocalDensity q (order k) N r K W P) (hc : Projects q U s x (order k) N ε W P) :
    Variation p b F (Shield.density univ (input W P f)) k (δ+ε) := by
  intro d hd g hg h₁
  obtain ⟨a,ha,ht,hw⟩ := h d hd g hg h₁
  simp_rw [input_density hl]
  rw [hw (fun y => coeff d (W y * Shield.density univ P y))]
  exact (abs_sub_le _ _ _).trans (add_le_add ht (hc d (hd.trans (order_ge k)) a ha))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen
end
