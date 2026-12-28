module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Definition
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Independent displacements of positions in a magnetic report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory

variable {Ω I : Type*} [TopologicalSpace Ω]

/-- Each position varies independently. The two components at that
position may have different velocities. -/
structure Motion (I Ω : Type*) [TopologicalSpace Ω] where
  delta : I → Axis → Fin 2 → ℝ → Ω → ℝ
  rate : I → Axis → Fin 2 → ℝ → Ω → ℝ
  zero : ∀ i b j ω, delta i b j 0 ω = 0
  continuous_delta : ∀ i b j, Continuous (Function.uncurry (delta i b j))
  continuous_rate : ∀ i b j, Continuous (Function.uncurry (rate i b j))
  derivative : ∀ i b j t ω, HasDerivAt (fun r => delta i b j r ω) (rate i b j t ω) t

namespace Motion

variable (P : Motion I Ω)

/-- Velocity entering the score at zero displacement. -/
def velocity (i : I) (b : Axis) (j : Fin 2) : Ω → ℝ := P.rate i b j 0

theorem continuous_velocity (i : I) (b : Axis) (j : Fin 2) :
    Continuous (P.velocity i b j) :=
  (P.continuous_rate i b j).comp (continuous_const.prodMk continuous_id)

/-- Linear paths suffice to evaluate all derivatives at distinct positions. -/
def affine (V : I → Axis → Fin 2 → Ω → ℝ) (hV : ∀ i b j, Continuous (V i b j)) :
    Motion I Ω where
  delta i b j t ω := t * V i b j ω
  rate i b j _ := V i b j
  zero := by intros; exact zero_mul _
  continuous_delta i b j := continuous_fst.mul ((hV i b j).comp continuous_snd)
  continuous_rate i b j := (hV i b j).comp continuous_snd
  derivative i b j t ω := by simpa using (hasDerivAt_id' t).mul_const (V i b j ω)

theorem velocity_affine (V : I → Axis → Fin 2 → Ω → ℝ) (hV : ∀ i b j, Continuous (V i b j)) :
    (affine V hV).velocity = V := rfl

open scoped Classical in
def move (S : I × Fin 2 → Ω → ℝ) (i : I) (b : Axis) (t : ℝ) (k : I × Fin 2) (ω : Ω) : ℝ :=
  S k ω + if k.1 = i then P.delta i b k.2 t ω else 0

variable {S : I × Fin 2 → Ω → ℝ}

theorem move_zero (S : I × Fin 2 → Ω → ℝ) (i : I) (b : Axis) :
    P.move S i b 0 = S := by
  funext k ω
  simp [move, zero]

theorem move_at (S : I × Fin 2 → Ω → ℝ) (i : I) (b : Axis) (t : ℝ) (j : Fin 2) (ω : Ω) :
    P.move S i b t (i, j) ω = S (i, j) ω + P.delta i b j t ω := by
  simp [move]

theorem move_other (S : I × Fin 2 → Ω → ℝ) {i k : I} (h : k ≠ i)
    (b : Axis) (t : ℝ) (j : Fin 2) :
    P.move S i b t (k, j) = S (k, j) := by
  funext ω
  simp [move, h]

theorem continuous_move (hS : ∀ k, Continuous (S k)) (i : I) (b : Axis) (k : I × Fin 2) :
    Continuous fun p : ℝ × Ω => P.move S i b p.1 k p.2 := by
  by_cases h : k.1 = i
  · simp only [move, ite_eq_left h]
    exact ((hS k).comp continuous_snd).add (P.continuous_delta i b k.2)
  simp only [move, ite_eq_right h, add_zero]
  exact (hS k).comp continuous_snd

theorem continuous_move_at (hS : ∀ k, Continuous (S k)) (i : I) (b : Axis)
    (t : ℝ) (k : I × Fin 2) :
    Continuous (P.move S i b t k) :=
  (P.continuous_move hS i b k).comp (continuous_const.prodMk continuous_id)

theorem score_other (S : I × Fin 2 → Ω → ℝ) (V : I → Axis → Fin 2 → Ω → ℝ)
    (y : I × Fin 2 → ℝ) {i k : I} (h : k ≠ i) (b a : Axis) (t : ℝ) :
    score (P.move S i b t) V y k a = score S V y k a := by
  funext ω
  simp only [score, P.move_other S h]

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
