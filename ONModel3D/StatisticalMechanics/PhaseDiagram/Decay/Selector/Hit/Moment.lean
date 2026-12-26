module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Row
import Mathlib.Tactic

/-! The mixed moments needed for the direction test. For a nonnegative window
all ordinary pairs can be removed by the row estimate. The paired root legs
remain in the base mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter Function MeasureTheory Set
open Far.Domination (link lookOn continuous_lookOn tendsto_mean tendsto_reading)
open scoped Topology BoundedContinuousFunction

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B : Finset Site} {y : Site}
  {M : SpinConfiguration N → Fin N → ℝ} {G : SpinConfiguration N → Fin N → Fin N → ℝ}
  {δ c : ℝ} {i j : Fin N}

open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Far (square square_nonneg)
open scoped ComplexConjugate

variable {X Y : SpinConfiguration N → ℂ} {a b : ℝ}

open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Tensor (corner point)

variable {l u : Fin 3 → ℝ} {ψ f : Space → ℝ} {L R : ℕ}

open Chain (sample newton)
open Duration (Window)

open Chain (coefficient)
open Metric

variable {w : Window} {p : ℕ}

/-- A moment of the squared norm of the magnetic window. -/
def raw (ν : ProbabilityMeasure (SpinConfiguration N)) (X : SpinConfiguration N → ℂ) (p : ℕ) : ℝ :=
  ∫ σ, (‖X σ‖ ^ 2) ^ p ∂ν.toMeasure

/-- The same moment with one additional pair tested against a double label. -/
def marked (ν : ProbabilityMeasure (SpinConfiguration N)) (X D : SpinConfiguration N → ℂ) (p : ℕ) : ℝ :=
  ∫ σ, (D σ * conj (X σ ^ 2)).re * (‖X σ‖ ^ 2) ^ p ∂ν.toMeasure

theorem raw_mass (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R L p : ℕ) (f : Space → ℝ) :
    let w := sample R L f
    raw ν (wave i j ν R L f) p = (p.factorial : ℝ) *
      (Graph.State.mass i j ν w (Multiset.replicate p w) / (axial i j ν R ^ p * 1)) := by
  dsimp only
  rw [Graph.State.mass, Multiset.card_replicate, mul_one, ← mul_div_assoc, mul_div_cancel₀ _
    (by positivity : (p.factorial : ℝ) ≠ 0), Duration.windowed_re, ← integral_div]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [wave, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt (Growth.axial_pos h hij R).le, Duration.spread, Multiset.map_replicate,
    Multiset.prod_replicate, ← mul_pow, Complex.mul_conj, ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem marked_mass (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R L p : ℕ) (f : Space → ℝ) :
    let w := sample R L f
    marked ν (wave i j ν R L f) (label i j ν R) p / coefficient i j ν R =
      ((p + 2).factorial : ℝ) * (Graph.State.mass i j ν w
        (Multiset.replicate p w + {Duration.unit 0, Duration.unit 0}) /
          (axial i j ν R ^ p * (double i j ν R * axial i j ν R * coefficient i j ν R))) := by
  dsimp only
  rw [Graph.State.mass, Multiset.card_add, Multiset.card_replicate,
    show ({Duration.unit 0, Duration.unit 0} : Multiset Window).card = 2 by simp,
    ← mul_div_assoc, mul_div_cancel₀ _ (by positivity : ((p + 2).factorial : ℝ) ≠ 0),
    Duration.windowed_re, marked, ← integral_div, ← integral_div]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  let z := coord i j (σ 0)
  let w := Duration.window i j (sample R L f) σ
  have h1 : w ^ p * (z * z) * conj w ^ (p + 2) =
      z ^ 2 * conj (w ^ 2) * ((‖w‖ ^ 2 : ℝ) : ℂ) ^ p := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_pow, pow_add, map_pow]
    ring
  simp only [Duration.spread, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, Duration.window_unit]
  rw [h1, ← Complex.ofReal_pow, Complex.re_mul_ofReal]
  have hg := (Growth.axial_pos h hij R).le
  simp only [label, wave, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt hg, ← Complex.ofReal_pow, map_div₀, Complex.conj_ofReal, div_mul_div_comm,
    ← Complex.ofReal_mul, Complex.div_ofReal_re]
  simp only [w, z, div_eq_mul_inv, mul_inv]
  ring

theorem row_limit (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (hr : Chain.IsFree i j ν) (hf : Continuous f)
    (hL : 1 ≤ L) (hs : tsupport f ⊆ ball 0 L) (hf0 : 0 ≤ f) (Q : Multiset Window)
    (hQ : ∀ q ∈ Q, 0 ≤ q) (c : ℕ → ℝ) {v : ℝ}
    (hbase : Tendsto (fun R => Graph.State.mass i j ν (sample R L f) Q / c R) atTop (𝓝 v)) (p : ℕ) :
    Tendsto (fun R => Graph.State.mass i j ν (sample R L f)
      (Multiset.replicate p (sample R L f) + Q) / (axial i j ν R ^ p * c R)) atTop
        (𝓝 (pair f f ^ p * v)) := by
  induction p with
  | zero => simpa using hbase
  | succ p ih =>
    let P R := Multiset.replicate p (sample R L f) + Q
    have hP (R : ℕ) (g) (hg : g ∈ P R) : 0 ≤ g := by
      rcases Multiset.mem_add.mp hg with h1 | h1
      · rw [Multiset.eq_of_mem_replicate h1]
        exact sample_nonneg hf0
      · exact hQ _ h1
    have h1 := factor_limit hN h hij hq hr hf hL hs hf0 P hP (p + Q.card)
      (fun _ => by simp [P])
    rw [pow_succ', mul_assoc]
    refine (h1.mul ih).congr fun R => ?_
    rw [Multiset.replicate_succ, Multiset.cons_add, step h hij (sample_nonneg hf0) (hP R),
      div_mul_div_comm, pow_succ', mul_assoc (axial i j ν R)]

theorem raw_nonneg_limit (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (hr : Chain.IsFree i j ν) (hf : Continuous f)
    (hL : 1 ≤ L) (hs : tsupport f ⊆ ball 0 L) (hf0 : 0 ≤ f) (p : ℕ) :
    Tendsto (fun R => raw ν (wave i j ν R L f) p) atTop (𝓝 ((p.factorial : ℝ) * pair f f ^ p)) := by
  have h1 := row_limit hN h hij hq hr hf hL hs hf0 0 (by simp) (fun _ => 1) (v := 1)
    (by simp [Graph.State.mass, Duration.windowed_zero]) p
  simp only [add_zero, mul_one] at h1
  simpa only [raw_mass h hij, mul_one] using h1.const_mul (p.factorial : ℝ)

theorem marked_nonneg_limit (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (hr : Chain.IsFree i j ν) (hf : Continuous f)
    (hL : 1 ≤ L) (hs : tsupport f ⊆ ball 0 L) (hf0 : 0 ≤ f) (ho : (0 : Space) ∉ tsupport f) (p : ℕ) :
    Tendsto (fun R => marked ν (wave i j ν R L f) (label i j ν R) p / coefficient i j ν R)
      atTop (𝓝 (((p + 2).factorial : ℝ) * (pair f f ^ p * newton f 0 ^ 2))) := by
  have h1 := row_limit hN h hij hq hr hf hL hs hf0 {Duration.unit 0, Duration.unit 0}
    (by simpa using Leg.unit_nonneg 0) _ (triple_limit h hij hr hf hs ho) p
  exact (h1.const_mul _).congr fun R => (marked_mass h hij R L p f).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
