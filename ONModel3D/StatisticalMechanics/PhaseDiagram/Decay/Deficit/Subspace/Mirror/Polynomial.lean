module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Mirror.Draw
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Mirror.Power

/-! The finite-dimensional end of the frequency estimate from the mirror overlap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Filter MeasureTheory ProbabilityTheory Table.Moment Finset

variable {Ω I J : Type} [MeasurableSpace Ω] [Fintype I] [Fintype J]

/-- The squared Euclidean length of a table. -/
def squares (U : I → Ω → ℝ) (σ : Ω) : ℝ := ∑ i, U i σ ^ 2

omit [MeasurableSpace Ω] in
theorem squares_nonneg (U : I → Ω → ℝ) (σ : Ω) : 0 ≤ squares U σ :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem squares_bounded {U : I → Ω → ℝ} (h : ∀ i, Bounded (U i)) :
    Bounded (squares U) := Bounded.sum univ fun i => (h i).pow 2

/-- Root mean square of the tensor at the past, prior to the history. -/
def energyNorm (μ : Measure Ω) (κ : Kernel Ω Ω) (U : I → Ω → ℝ) (G : J → Ω → ℝ) (a : ℕ) : ℝ :=
  Real.sqrt (∫ σ, energy κ U G a σ ∂μ)

/-- The two lengths from the first line of positive/polynomial.md (1). -/
def CoarseMoment (μ : Measure Ω) (U : I → Ω → ℝ) (r K : ℕ) : Prop :=
  (∫ σ, squares U σ ^ (8 * order K r) ∂μ) ≤ ((r:ℝ)^K)^(16 * order K r)

def FineMoment (μ : Measure Ω) (G : J → Ω → ℝ) (r K : ℕ) : Prop :=
  (∫ σ, squares G σ ^ 2 ∂μ) ≤ ((r:ℝ)^(K*r))^4

variable {N : ℕ+}

/-- The scalar powers after paying for the exceptional slots. -/
def Powers (ν : ProbabilityMeasure (SpinConfiguration N)) (p : ℤ)
    (U : I → SpinConfiguration N → ℝ) (G : J → SpinConfiguration N → ℝ)
    (H : SpinConfiguration N → ℝ) (r K f : ℕ) (z : ℝ) : Prop :=
  let O := Table.Moment.overlap (fun σ i => U i σ) H
  let D := Table.Moment.pair (fun σ y => G y σ)
  (∫ σ, O (σ, flip p σ) ^ (8 * order K r) ∂ν.toMeasure) ≤
    (((2*r:ℕ):ℝ)^(0.53:ℝ)) ^ (8 * order K r) ∧
  ∀ n ≤ order K r, |∫ σ, D (σ, flip p σ) * O (σ, flip p σ)^n ∂ν.toMeasure| ≤
    ((r:ℝ)^z)^2 * ((2*r:ℕ):ℝ)^(0.53*((f:ℝ)+n))

/-- Applying the scalar polynomial estimate to one projected table. The
threshold is uniform in the spaces of the two tables. -/
theorem polynomial (K : ℕ) (hK : 1 ≤ K) :
    ∀ᶠ r : ℕ in atTop, ∀ {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
      {p : ℤ} {I J : Type} [Fintype I] [Fintype J] {U : I → SpinConfiguration N → ℝ}
      {G : J → SpinConfiguration N → ℝ} {H : SpinConfiguration N → ℝ}
      {f a : ℕ} {z : ℝ}, Threshold.BoundaryState β ν → (∀ i, Front p (U i)) →
      (∀ y, Front p (G y)) → Front p H → 0 ≤ z → CoarseMoment ν.toMeasure U r K →
      FineMoment ν.toMeasure G r K → Powers ν p U G H r K f z → a ≤ 2*r → f ≤ 2*r →
      energyNorm ν.toMeasure (draw ν p) U G a ≤ (r:ℝ)^score r a f z 0.0001 := by
  obtain ⟨C, hC, hp⟩ := polynomial_moment (cast_one hK)
  filter_upwards [polynomial_cost C hC, eventually_ge_atTop 2] with r hc hr
    N β ν p I J _ _ U G H f a z h hU hG hH hz hm hg hs ha hf
  have hr' := cast_one (by omega : 1 ≤ r)
  have hu (i) := (hU i).bounded
  have hv (y) := (hG y).bounded
  let X := sample hu hv hH.bounded
  have hb := Real.one_le_rpow hr' hz
  have hx := hp (2*r) (by omega) (order K r) (order_even K r) (order_cast K r).ge
    ((order_cast K r).le.trans (by linarith)) _ _ _ _ X ν.toMeasure (draw ν p) ((r:ℝ)^z) f hb
  have h₁ := (integral_draw ν p ((squares_bounded hu).pow (8 * order K r))).trans_le
    (show (∫ σ, squares U σ ^ (8 * order K r) ∂ν.toMeasure) ≤ _ from hm)
  have h₂ := (integral_draw ν p ((squares_bounded hv).pow 2)).trans_le
    (show (∫ σ, squares G σ ^ 2 ∂ν.toMeasure) ≤ _ from hg)
  have h₃ := Factors.overlap hU hH
  have h₄ := Factors.pair hG
  have h₅ := Real.rpow_le_rpow (Nat.cast_nonneg r)
    (Nat.cast_le.mpr (by omega : r ≤ 2*r)) (Nat.cast_nonneg (α := ℝ) K)
  have h₆ : (r:ℝ)^(K*r) ≤ ((r:ℝ)^z) * ((2*r:ℕ):ℝ)^((K:ℝ)*((2*r:ℕ):ℝ)) := by
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hb)
    rw [pow_mul, ← Real.rpow_natCast (r:ℝ) K, Real.rpow_mul_natCast (Nat.cast_nonneg (2*r))]
    refine (pow_le_pow_left₀ (by positivity) h₅ r).trans ?_
    exact pow_le_pow_right₀ (Real.one_le_rpow (cast_one (by omega)) (by positivity)) (by omega)
  have h₇ := hx (h₁.trans (pow_le_pow_left₀ (by positivity)
    ((Real.rpow_natCast _ _).symm.le.trans h₅) _))
    (h₂.trans (pow_le_pow_left₀ (by positivity) h₆ _))
    (((h₃.pow _).reflected h).trans_le hs.1)
    (fun n hn => (congrArg abs ((h₄.mul (h₃.pow n)).reflected h)).trans_le (hs.2 n hn)) a ha
  rw [show X.moment (draw ν p) a = energy (draw ν p) U G a from
    moment_eq_energy _ hu hv hH.bounded _] at h₇
  exact h₇.trans (hc ha hf z)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
