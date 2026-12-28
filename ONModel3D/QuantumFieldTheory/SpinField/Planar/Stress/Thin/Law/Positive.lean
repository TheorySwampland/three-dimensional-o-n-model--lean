module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Exponential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Even

/-!
# Signed estimates from the two positive Laplace bounds

At the lattice level only the second moment is uniformly bounded for
a signed reading by this argument. Higher powers are truncated first.
The price of the truncation multiplies only the square of the error
in the half-turn identity.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics
open scoped Topology

open OrderedPhase Laplace
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)

def majorant (k : ℕ) (D x y : ℝ) : ℝ :=
  4^k * k.factorial * (Real.exp x + Real.exp y) + 16 * D * (x+y)^2

theorem majorant_nonneg (k : ℕ) {D : ℝ} (hD : 0 ≤ D) (x y : ℝ) :
    0 ≤ majorant k D x y := by unfold majorant; positivity

private theorem majorant_of_exp {k : ℕ} {D x y w u a : ℝ} (hD : 0 ≤ D)
    (hu : |w| ≤ 4 * u) (heu : Real.exp u ≤ Real.exp x + Real.exp y)
    (ha : a ≤ |w|^k) : a ≤ majorant k D x y := by
  have hpos : 0 ≤ u := by linarith [abs_nonneg w]
  have hp : u^k ≤ k.factorial * (Real.exp x + Real.exp y) := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp ((Real.pow_div_factorial_le_exp _ hpos k).trans heu)
  refine (ha.trans (pow_le_pow_left₀ (abs_nonneg w) hu k)).trans ?_
  unfold majorant
  rw [mul_pow, mul_assoc ((4 : ℝ)^k)]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)

private theorem majorant_of_abs {k : ℕ} {D x y w a : ℝ} (hD : 0 ≤ D)
    (hw : |w| ≤ 2 * |x|) (ha : a ≤ |w|^k) (hs : a ≤ D * w^2) :
    a ≤ majorant k D x y := by
  by_cases h : |w| ≤ 4 * x
  · exact majorant_of_exp hD h (le_add_of_nonneg_right (Real.exp_pos y).le) ha
  by_cases h' : |w| ≤ 4 * y
  · exact majorant_of_exp hD h' (le_add_of_nonneg_left (Real.exp_pos x).le) ha
  have hw' : |w| ≤ 4 * |x+y| := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx] at hw
      linarith
    rw [abs_of_nonpos hx] at hw
    linarith [neg_le_abs (x+y)]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hw' 2
  rw [mul_pow, sq_abs, sq_abs] at hsq
  unfold majorant
  exact le_add_of_nonneg_of_le (by positivity) (hs.trans
    ((mul_le_mul_of_nonneg_left hsq hD).trans_eq (by ring)))

theorem majorant_sub {k : ℕ} {D x y u v a : ℝ} (hD : 0 ≤ D)
    (ha : a ≤ |x-y|^k) (hs : a ≤ D * (x-y)^2) :
    a ≤ majorant k D x u + majorant k D y v := by
  rcases le_total |x| |y| with h | h
  · exact le_add_of_nonneg_of_le (majorant_nonneg k hD _ _)
      (majorant_of_abs hD (by linarith [abs_sub x y]) ha hs)
  exact le_add_of_le_of_nonneg (majorant_of_abs hD (by linarith [abs_sub x y]) ha hs)
    (majorant_nonneg k hD _ _)

variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {U Uπ : Site → Ω → ℝ} {V : Finset Site} {C : ℝ} {q : ℕ} {p : Site → ℝ}

def cost (C : ℝ) : ℝ :=
  Real.exp (C^2 * sampleConstant + C^2 * (sampleConstant * rowConstant))

def penalty (C : ℝ) : ℝ := C * (sampleConstant * rowConstant)

def bound (C : ℝ) (k : ℕ) : ℝ := 4^k * k.factorial * (cost C + cost C)

theorem bound_nonneg (C : ℝ) (k : ℕ) : 0 ≤ bound C k := by
  unfold bound cost
  positivity

theorem penalty_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ penalty C :=
  mul_nonneg hC (mul_nonneg sampleConstant_pos.le rowConstant_pos.le)

def observed (U : Site → Ω → ℝ) (V : Finset Site) (q : ℕ) (p : Site → ℝ) : Ω → ℝ :=
  read U V (fun i => scale q * p i)

theorem Sample.coeff (h : Sample V q p) (i : Site) (hi : i ∈ V) : 0 ≤ scale q * p i :=
  mul_nonneg (scale_nonneg q) (h.nonneg _ hi)

theorem Sample.exp_bound (h : Sample V q p) (hq : 1 ≤ q) (hb : Bounds ρ U Uπ C) :
    (∫ ω, Real.exp (observed U V q p ω) ∂ρ) ≤ cost C := by
  refine (hb.exp_read_le h.coeff).trans (Real.exp_le_exp.mpr ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left (h.square hq) (sq_nonneg C))
    (mul_le_mul_of_nonneg_left (h.energy hq) (sq_nonneg C))

theorem Sample.exp_pi_bound (h : Sample V q p) (hq : 1 ≤ q)
    (hb : Bounds ρ U Uπ C) (ht : HalfTurn ρ U Uπ) :
    (∫ ω, Real.exp (observed Uπ V q p ω) ∂ρ) ≤ cost C := by
  unfold observed
  rw [← integral_map (hb.bounded_read_pi V _).meas.aemeasurable
    (Real.continuous_exp.aestronglyMeasurable),
    ht V _, integral_map (hb.bounded_read V _).meas.aemeasurable
    Real.continuous_exp.aestronglyMeasurable]
  exact h.exp_bound hq hb

theorem Sample.even_bound (h : Sample V q p) (hq : 1 ≤ q)
    (hb : Bounds ρ U Uπ C) :
    (∫ ω, (observed U V q p ω + observed Uπ V q p ω)^2 ∂ρ) ≤ penalty C / q := by
  unfold penalty
  rw [mul_div_assoc]
  exact (hb.even_read_le h.coeff).trans (mul_le_mul_of_nonneg_left
    (h.energy_square hq) hb.nonneg)

omit [IsProbabilityMeasure ρ] in
theorem bounded_majorant (hb : Bounds ρ U Uπ C) (k : ℕ) (D : ℝ) :
    Bounded (fun ω => majorant k D (observed U V q p ω) (observed Uπ V q p ω)) := by
  have hx : Bounded (observed U V q p) := hb.bounded_read V _
  have hy : Bounded (observed Uπ V q p) := hb.bounded_read_pi V _
  exact ((((bounded_exp hx).add (bounded_exp hy)).const_mul _).add
    (((hx.add hy).pow 2).const_mul _))

theorem Sample.integral_majorant (h : Sample V q p) (hq : 1 ≤ q)
    (hb : Bounds ρ U Uπ C) (ht : HalfTurn ρ U Uπ) (k : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    (∫ ω, majorant k D (observed U V q p ω) (observed Uπ V q p ω) ∂ρ) ≤
      bound C k + 16 * D * (penalty C / q) := by
  have hx : Bounded (observed U V q p) := hb.bounded_read V _
  have hy : Bounded (observed Uπ V q p) := hb.bounded_read_pi V _
  have h₁ := bounded_exp hx
  have h₂ := bounded_exp hy
  unfold majorant bound
  rw [integral_add (((h₁.add h₂).const_mul _).integrable ρ)
    ((((hx.add hy).pow 2).const_mul _).integrable ρ),
    integral_const_mul, integral_const_mul, integral_add (h₁.integrable ρ) (h₂.integrable ρ)]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (h.exp_bound hq hb) (h.exp_pi_bound hq hb ht)) (by positivity))
    (mul_le_mul_of_nonneg_left (h.even_bound hq hb) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law
end
