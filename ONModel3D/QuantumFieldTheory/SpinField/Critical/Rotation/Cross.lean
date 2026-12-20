module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Bounded separate continuations on a real cross. The transverse
parameter is real and the bound is uniform in that parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open Function Set

def rightPlane : Set ℂ := {z | 0 < z.re}

def band (h : ℝ) : Set ℂ := {z | |z.im| < h}

/-- The real trace of the extension is prescribed only on U. -/
structure Slice (U : Set ℂ) (p : ℝ → ℝ → ℂ) where
  value : ℂ → ℝ → ℂ
  bound : ℝ
  nonneg : 0 ≤ bound
  continuous : ContinuousOn (uncurry value) (U ×ˢ univ)
  diff : ∀ y, DifferentiableOn ℂ (fun z => value z y) U
  size : ∀ z ∈ U, ∀ y, ‖value z y‖ ≤ bound
  trace : ∀ x : ℝ, (x : ℂ) ∈ U → ∀ y, value x y = p x y

structure Cross (U : Set ℂ) (p : ℝ → ℝ → ℂ) : Prop where
  first : Nonempty (Slice U p)
  second : Nonempty (Slice U (swap p))

variable {U : Set ℂ} {p q : ℝ → ℝ → ℂ}

def Slice.zero (U : Set ℂ) : Slice U (fun _ _ => 0) where
  value _ _ := 0
  bound := 0
  nonneg := le_rfl
  continuous := continuousOn_const
  diff _ := differentiableOn_const _
  size _ _ _ := norm_zero.le
  trace _ _ _ := rfl

def Slice.add (f : Slice U p) (g : Slice U q) : Slice U (fun x y => p x y + q x y) where
  value z y := f.value z y + g.value z y
  bound := f.bound + g.bound
  nonneg := add_nonneg f.nonneg g.nonneg
  continuous := f.continuous.add g.continuous
  diff y := (f.diff y).add (g.diff y)
  size z hz y := (norm_add_le ..).trans (add_le_add (f.size z hz y) (g.size z hz y))
  trace x hx y := by rw [f.trace x hx y,g.trace x hx y]

def Slice.mul (f : Slice U p) (c : ℂ) : Slice U (fun x y => c * p x y) where
  value z y := c * f.value z y
  bound := ‖c‖ * f.bound
  nonneg := mul_nonneg (norm_nonneg _) f.nonneg
  continuous := continuousOn_const.mul f.continuous
  diff y := (differentiableOn_const _).mul (f.diff y)
  size z hz y := by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (f.size z hz y) (norm_nonneg _)
  trace x hx y := by rw [f.trace x hx y]

theorem Cross.zero (U : Set ℂ) : Cross U (fun _ _ => 0) := ⟨⟨Slice.zero U⟩,⟨Slice.zero U⟩⟩

theorem Cross.add (h : Cross U p) (g : Cross U q) :
    Cross U (fun x y => p x y + q x y) :=
  ⟨⟨h.first.some.add g.first.some⟩,⟨h.second.some.add g.second.some⟩⟩

theorem Cross.mul (h : Cross U p) (c : ℂ) : Cross U (fun x y => c * p x y) :=
  ⟨⟨h.first.some.mul c⟩,⟨h.second.some.mul c⟩⟩

theorem Cross.sum {ι : Type*} (S : Finset ι) {P : ι → ℝ → ℝ → ℂ}
    (h : ∀ i, Cross U (P i)) : Cross U (fun x y => ∑ i ∈ S, P i x y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Cross.zero U
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem band.exp : MapsTo Complex.exp (band (Real.pi/2)) rightPlane := by
  intro z hz
  change 0 < (Complex.exp z).re
  rw [Complex.exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hz))

def Slice.logarithmic (f : Slice rightPlane p) :
    Slice (band (Real.pi/2)) (fun x y => p (Real.exp x) (Real.exp y)) where
  value z y := f.value (Complex.exp z) (Real.exp y)
  bound := f.bound
  nonneg := f.nonneg
  continuous := f.continuous.comp
    ((Complex.continuous_exp.comp continuous_fst).prodMk
      (Real.continuous_exp.comp continuous_snd)).continuousOn
    (fun _ hz => ⟨band.exp hz.1,mem_univ _⟩)
  diff y := (f.diff (Real.exp y)).comp Complex.differentiable_exp.differentiableOn band.exp
  size z hz y := f.size _ (band.exp hz) _
  trace x _ y := by
    rw [← Complex.ofReal_exp]
    exact f.trace (Real.exp x) (Real.exp_pos x) _

theorem Cross.logarithmic (h : Cross rightPlane p) :
    Cross (band (Real.pi/2)) (fun x y => p (Real.exp x) (Real.exp y)) :=
  ⟨⟨h.first.some.logarithmic⟩,⟨h.second.some.logarithmic⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
