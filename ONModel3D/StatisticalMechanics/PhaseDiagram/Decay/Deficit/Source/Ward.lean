module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Turn

/-! Four Ward identities for the weighted second powers with an exponential weight in the
trace of one plane, for one axis outside of the plane. They take the place of the
integrals over the rotations in cascade/tilt.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j a o b k l : Fin N}
  {G G' : SpinConfiguration N → ℝ} {S : Finset Site} {v : Site → ℝ} {c t : ℝ}

/-- A constant minus the trace of the plane `(i, j)`. -/
def level (S : Finset Site) (v : Site → ℝ) (c : ℝ) (i j : Fin N) (σ : SpinConfiguration N) : ℝ :=
  c - (gram S v i i σ + gram S v j j σ)

@[fun_prop] theorem continuous_level (S : Finset Site) (v : Site → ℝ) (c : ℝ) (i j : Fin N) :
    Continuous (level S v c i j) :=
  continuous_const.sub ((continuous_gram S v i i).add (continuous_gram S v j j))

theorem level_comm (S : Finset Site) (v : Site → ℝ) (c : ℝ) (i j : Fin N) :
    level S v c i j = level S v c j i := funext fun σ => by rw [level, level, add_comm]

/-- The exponential weight. -/
def heat (S : Finset Site) (v : Site → ℝ) (c t : ℝ) (i j : Fin N) (σ : SpinConfiguration N) : ℝ :=
  Real.exp (t * level S v c i j σ)

@[fun_prop] theorem continuous_heat (S : Finset Site) (v : Site → ℝ) (c t : ℝ) (i j : Fin N) :
    Continuous (heat S v c t i j) := by
  unfold heat
  fun_prop

theorem heat_pos (σ : SpinConfiguration N) : 0 < heat S v c t i j σ := Real.exp_pos _

theorem heat_comm (S : Finset Site) (v : Site → ℝ) (c t : ℝ) (i j : Fin N) :
    heat S v c t i j = heat S v c t j i := funext fun σ => by rw [heat, heat, level_comm]

theorem level_turn (h : a ≠ b) (ho : o ≠ a) (hb : o ≠ b) :
    Turns h (level S v c a o) fun σ => -(2 * gram S v a b σ) :=
  ((Turns.const h c).sub ((turn_first h).add (turn_other h ho hb ho hb))).congr fun σ => by ring

/-- The derivative of a product with the weight has zero mean. -/
theorem ward (hs : IsSpinSymmetric ν) (h : a ≠ b) (ho : o ≠ a) (hb : o ≠ b)
    {G D : SpinConfiguration N → ℝ} (hG : Turns h G D) (cG : Continuous G) (cD : Continuous D) :
    ∫ σ, (D σ - 2 * t * gram S v a b σ * G σ) * heat S v c t a o σ ∂ν.toMeasure = 0 := by
  have h1 : Turns h (fun σ => G σ * heat S v c t a o σ)
      fun σ => (D σ - 2 * t * gram S v a b σ * G σ) * heat S v c t a o σ :=
    (hG.mul ((Turns.const h t).mul (level_turn (S := S) (v := v) (c := c) h ho hb)).exp).congr
      fun σ => by
        simp only [heat]
        ring
  exact h1.mean hs (by fun_prop) (by fun_prop)

theorem heat_add {X Y : SpinConfiguration N → ℝ} (cX : Continuous X) (cY : Continuous Y)
    (hX : ∫ σ, X σ * heat S v c t i j σ ∂ν.toMeasure = 0)
    (hY : ∫ σ, Y σ * heat S v c t i j σ ∂ν.toMeasure = 0) :
    ∫ σ, (X σ + Y σ) * heat S v c t i j σ ∂ν.toMeasure = 0 := by
  have h1 := mean_add (ν := ν) (F := fun σ => X σ * heat S v c t i j σ)
    (G := fun σ => Y σ * heat S v c t i j σ) (by fun_prop) (by fun_prop)
  simp only [add_mul]
  rw [h1, hX, hY, add_zero]

/-- Two observables of the two axes of the plane. -/
theorem ward_pair (hs : IsSpinSymmetric ν) (hij : i ≠ j) (hi : i ≠ b) (hj : j ≠ b)
    {G D G' D' : SpinConfiguration N → ℝ} (hG : Turns hi G D) (cG : Continuous G)
    (cD : Continuous D) (hG' : Turns hj G' D') (cG' : Continuous G') (cD' : Continuous D') :
    ∫ σ, ((D σ - 2 * t * gram S v i b σ * G σ) + (D' σ - 2 * t * gram S v j b σ * G' σ)) *
      heat S v c t i j σ ∂ν.toMeasure = 0 := by
  have h1 := ward (S := S) (v := v) (c := c) (t := t) hs hi hij.symm hj hG cG cD
  have h2 := ward (S := S) (v := v) (c := c) (t := t) hs hj hij hi hG' cG' cD'
  rw [heat_comm S v c t j i] at h2
  exact heat_add (by fun_prop) (by fun_prop) h1 h2

/-- The square of the row of the axis `b`. -/
def rowSquare (S : Finset Site) (v : Site → ℝ) (i j b : Fin N) (σ : SpinConfiguration N) : ℝ :=
  gram S v i b σ ^ 2 + gram S v j b σ ^ 2

@[fun_prop] theorem continuous_rowSquare (S : Finset Site) (v : Site → ℝ) (i j b : Fin N) :
    Continuous (rowSquare S v i j b) := by unfold rowSquare; fun_prop

/-- The square of the traceless part of the plane. -/
def gapSquare (S : Finset Site) (v : Site → ℝ) (i j : Fin N) (σ : SpinConfiguration N) : ℝ :=
  (gram S v i i σ - gram S v j j σ) ^ 2 + 4 * gram S v i j σ ^ 2

@[fun_prop] theorem continuous_gapSquare (S : Finset Site) (v : Site → ℝ) (i j : Fin N) :
    Continuous (gapSquare S v i j) := by unfold gapSquare; fun_prop

/-- The traceless part of the plane between the row of the axis `b` and itself. -/
def twist (S : Finset Site) (v : Site → ℝ) (i j b : Fin N) (σ : SpinConfiguration N) : ℝ :=
  (gram S v i i σ - gram S v j j σ) / 2 * (gram S v i b σ ^ 2 - gram S v j b σ ^ 2) +
    2 * gram S v i j σ * (gram S v i b σ * gram S v j b σ)

@[fun_prop] theorem continuous_twist (S : Finset Site) (v : Site → ℝ) (i j b : Fin N) :
    Continuous (twist S v i j b) := by unfold twist; fun_prop

theorem twist_le (σ : SpinConfiguration N) :
    2 * twist S v i j b σ ≤ √(gapSquare S v i j σ) * rowSquare S v i j b σ := by
  have h1 : 0 ≤ gapSquare S v i j σ := by unfold gapSquare; positivity
  have h2 : 0 ≤ rowSquare S v i j b σ := by unfold rowSquare; positivity
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) h2)
  rw [mul_pow (√_), Real.sq_sqrt h1]
  unfold twist gapSquare rowSquare
  generalize gram S v i i σ - gram S v j j σ = x
  generalize gram S v i j σ = m
  generalize gram S v i b σ = p
  generalize gram S v j b σ = q
  nlinarith [sq_nonneg (x * (2 * (p * q)) - 2 * m * (p ^ 2 - q ^ 2))]

section Plane

variable (hs : IsSpinSymmetric ν) (hij : i ≠ j) (hi : i ≠ b) (hj : j ≠ b)
include hs hij hi hj

/-- The identity of first order. -/
theorem ward_first : ∫ σ, (2 * gram S v b b σ - (gram S v i i σ + gram S v j j σ) -
    2 * t * rowSquare S v i j b σ) * heat S v c t i j σ ∂ν.toMeasure = 0 := by
  have h := ward_pair (S := S) (v := v) (c := c) (t := t) hs hij hi hj
    (turn_mixed (S := S) (v := v) hi) (by fun_prop) (by fun_prop)
    (turn_mixed (S := S) (v := v) hj) (by fun_prop) (by fun_prop)
  refine Eq.trans (integral_congr_ae (.of_forall fun σ => ?_)) h
  beta_reduce
  unfold rowSquare
  ring

/-- The identity with one more factor of the trace. -/
theorem ward_second : ∫ σ, ((2 * gram S v b b σ - (gram S v i i σ + gram S v j j σ)) *
    level S v c i j σ - 2 * rowSquare S v i j b σ -
      2 * t * (rowSquare S v i j b σ * level S v c i j σ)) * heat S v c t i j σ ∂ν.toMeasure = 0 := by
  have h1 := (turn_mixed (S := S) (v := v) hi).mul (level_turn (S := S) (v := v) (c := c) hi hij.symm hj)
  have h2 := (turn_mixed (S := S) (v := v) hj).mul (level_turn (S := S) (v := v) (c := c) hj hij hi)
  rw [level_comm S v c j i] at h2
  have h := ward_pair (S := S) (v := v) (c := c) (t := t) hs hij hi hj h1 (by fun_prop)
    (by fun_prop) h2 (by fun_prop) (by fun_prop)
  refine Eq.trans (integral_congr_ae (.of_forall fun σ => ?_)) h
  beta_reduce
  unfold rowSquare
  ring

/-- The identity of the traceless part of the plane. -/
theorem ward_third : ∫ σ, (2 * rowSquare S v i j b σ - gapSquare S v i j σ / 2 -
    2 * t * twist S v i j b σ) * heat S v c t i j σ ∂ν.toMeasure = 0 := by
  have e1 := turn_first (S := S) (v := v) hi
  have e2 := turn_other (S := S) (v := v) hi hij.symm hj hij.symm hj
  have e3 := turn_left (S := S) (v := v) hi hij.symm hj
  have e4 := turn_right (S := S) (v := v) hi hij.symm hj
  have e5 := turn_mixed (S := S) (v := v) hi
  have f1 := turn_first (S := S) (v := v) hj
  have f2 := turn_other (S := S) (v := v) hj hij hi hij hi
  have f3 := turn_left (S := S) (v := v) hj hij hi
  have f4 := turn_right (S := S) (v := v) hj hij hi
  have f5 := turn_mixed (S := S) (v := v) hj
  rw [gram_comm S v b j] at e4
  rw [gram_comm S v b i] at f4
  rw [gram_comm S v j i] at f3 f4
  have h1 := (((Turns.const hi (1/2)).mul (e1.sub e2)).mul e5).add (e3.mul e4)
  have h2 := (((Turns.const hj (1/2)).mul (f1.sub f2)).mul f5).add (f3.mul f4)
  have h := ward_pair (S := S) (v := v) (c := c) (t := t) hs hij hi hj h1 (by fun_prop)
    (by fun_prop) h2 (by fun_prop) (by fun_prop)
  refine Eq.trans (integral_congr_ae (.of_forall fun σ => ?_)) h
  beta_reduce
  rw [gram_comm S v b j, gram_comm S v b i]
  unfold rowSquare gapSquare twist
  ring

/-- The identity of the fourth order for one axis. -/
theorem ward_fourth : ∫ σ, ((4 * gram S v b b σ - 2 * (gram S v i i σ + gram S v j j σ)) *
    rowSquare S v i j b σ - 2 * twist S v i j b σ - 2 * t * rowSquare S v i j b σ ^ 2) *
      heat S v c t i j σ ∂ν.toMeasure = 0 := by
  have e4 := turn_right (S := S) (v := v) hi hij.symm hj
  have e5 := turn_mixed (S := S) (v := v) hi
  have f4 := turn_right (S := S) (v := v) hj hij hi
  have f5 := turn_mixed (S := S) (v := v) hj
  rw [gram_comm S v b j] at e4
  rw [gram_comm S v b i, gram_comm S v j i] at f4
  have h1 := ((e5.mul e5).add (e4.mul e4)).mul e5
  have h2 := ((f4.mul f4).add (f5.mul f5)).mul f5
  have h := ward_pair (S := S) (v := v) (c := c) (t := t) hs hij hi hj h1 (by fun_prop)
    (by fun_prop) h2 (by fun_prop) (by fun_prop)
  refine Eq.trans (integral_congr_ae (.of_forall fun σ => ?_)) h
  beta_reduce
  unfold rowSquare twist
  ring

end Plane

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
