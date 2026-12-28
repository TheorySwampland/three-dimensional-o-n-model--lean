module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Scale

/-! # Positive and negative parts of a signed reading -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {H Hπ : Site → Ω → ℝ} {C D M ε : ℝ} {V W : Finset Site} {p r : Site → ℝ} {q : ℕ}

open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)

omit [MeasurableSpace Ω] in
theorem read_mul (H : Site → Ω → ℝ) (V : Finset Site) (p : Site → ℝ) (t : ℝ) (ω : Ω) :
    read H V (fun i => t * p i) ω = t * read H V p ω := by
  simp only [read, Finset.mul_sum, mul_assoc]

theorem Weights.mul (hp : Weights p V q ε M) {t : ℝ} (ht : 0 ≤ t) :
    Weights (fun i => t * p i) V q ε (t*M) := by
  refine ⟨hp.pos, hp.window, fun i hi => mul_nonneg ht (hp.nonneg i hi), fun i hi => ?_⟩
  rw [mul_left_comm _ t]
  exact mul_le_mul_of_nonneg_left (hp.le i hi) ht

/-- Replace the subtracted positive reading by the reading at angle π.
The change is small in mean square and permits one-sided exponential estimates. -/
def turned (H Hπ : Site → Ω → ℝ) (V : Finset Site) (p r : Site → ℝ) (ω : Ω) : ℝ :=
  read H V p ω + read Hπ V r ω

theorem Bounds.bounded_turned (h : Bounds ν H Hπ C) (V : Finset Site) (p r : Site → ℝ) :
    Bounded (turned H Hπ V p r) :=
  (h.bounded_read V p).add (h.bounded_read_pi V r)

variable [IsProbabilityMeasure ν]

theorem Bounds.exp_mul_le (h : Bounds ν H Hπ C) (hp : Weights p V q ε M)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, Real.exp (t * read H V p ω) ∂ν) ≤ Real.exp (rate C * ε^5 * (t*M)^2) := by
  simpa only [read_mul] using h.exp_scaled (hp.mul ht)

omit [IsProbabilityMeasure ν] in
theorem HalfTurn.exp_mul (hπ : HalfTurn ν H Hπ) (h : Bounds ν H Hπ C)
    (V : Finset Site) (p : Site → ℝ) (t : ℝ) :
    (∫ ω, Real.exp (t * read Hπ V p ω) ∂ν) =
      ∫ ω, Real.exp (t * read H V p ω) ∂ν := by
  have he : Measurable (fun x : ℝ => Real.exp (t * x)) := by fun_prop
  rw [← integral_map (h.bounded_read_pi V p).meas.aemeasurable he.aestronglyMeasurable,
    hπ V p, integral_map (h.bounded_read V p).meas.aemeasurable he.aestronglyMeasurable]

theorem Bounds.turned_exp (h : Bounds ν H Hπ C) (hπ : HalfTurn ν H Hπ)
    (hp : Weights p V q ε M) (hr : Weights r V q ε M) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, Real.exp (t * turned H Hπ V p r ω) ∂ν) ≤
      Real.exp (rate C * ε^5 * (2*t*M)^2) := by
  have he (x y : ℝ) : 2 * Real.exp (t * (x+y)) ≤
      Real.exp (2*t*x) + Real.exp (2*t*y) := by
    rw [mul_add, Real.exp_add, mul_assoc 2 t x, mul_assoc 2 t y,
      two_mul (t*x), two_mul (t*y),
      Real.exp_add, Real.exp_add]
    linarith only [sq_nonneg (Real.exp (t*x) - Real.exp (t*y))]
  have ha := (bounded_exp ((h.bounded_read V p).const_mul (2*t))).integrable ν
  have hb := (bounded_exp ((h.bounded_read_pi V r).const_mul (2*t))).integrable ν
  have hc := ((bounded_exp ((h.bounded_turned V p r).const_mul t)).const_mul 2).integrable ν
  have hi := integral_mono hc (ha.add hb) fun ω => he (read H V p ω) (read Hπ V r ω)
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add ha hb, hπ.exp_mul h V r (2*t)] at hi
  have ht' : 0 ≤ 2*t := by positivity
  linarith only [hi, h.exp_mul_le hp ht', h.exp_mul_le hr ht']


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
