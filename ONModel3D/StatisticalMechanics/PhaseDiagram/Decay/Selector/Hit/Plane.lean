module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Shift
import Mathlib.Tactic

/-! Trace comparison in the selected plane. In the argument of plateau/hit.md (3),
take just the perpendicular direction in the plane of `i,j`. The trace of the restriction
is `2 / N` after averaging. The projected traceless matrix is one complex double label,
so the subsequent test needs just the one-plane contraction rule. -/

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

open scoped ComplexConjugate

/-- The planar magnetic prediction. -/
def spin (i j : Fin N) (M : Fin N → ℝ) : ℂ := M i + Complex.I * M j

/-- The planar traceless prediction, in complex notation. -/
def tensor (i j : Fin N) (G : Fin N → Fin N → ℝ) : ℂ :=
  G i i - G j j + Complex.I * (2 * G i j)

/-- The bounded regularization of the square of a direction. -/
def phase (δ : ℝ) (z : ℂ) : ℂ := z ^ 2 / ((‖z‖ ^ 2 + δ : ℝ) : ℂ)

/-- The error in its length. -/
def loss (δ : ℝ) (z : ℂ) : ℝ := δ / (‖z‖ ^ 2 + δ)

def planar (δ : ℝ) (z D : ℂ) : ℝ := (D * conj (phase δ z)).re + loss δ z * ‖D‖

theorem continuous_spin (i j : Fin N) : Continuous (spin i j) := by unfold spin; fun_prop

theorem continuous_tensor (i j : Fin N) : Continuous (tensor i j) := by unfold tensor; fun_prop

theorem continuous_phase (hδ : 0 < δ) : Continuous (phase δ) :=
  (continuous_id.pow 2).div₀ (Complex.continuous_ofReal.comp
    ((continuous_norm.pow 2).add continuous_const)) fun z => Complex.ofReal_ne_zero.mpr
      (by dsimp; positivity)

theorem continuous_loss (hδ : 0 < δ) : Continuous (loss δ) :=
  continuous_const.div₀ ((continuous_norm.pow 2).add continuous_const) fun _ => by positivity

theorem planar_continuous {X : Type} [TopologicalSpace X] {z D : X → ℂ} (hδ : 0 < δ)
    (hz : Continuous z) (hD : Continuous D) : Continuous fun x => planar δ (z x) (D x) :=
  (Complex.continuous_re.comp (hD.mul (Complex.continuous_conj.comp
    ((continuous_phase hδ).comp hz)))).add (((continuous_loss hδ).comp hz).mul hD.norm)

theorem spin_norm (i j : Fin N) (m : Fin N → ℝ) :
    ‖spin i j m‖ ^ 2 = m i ^ 2 + m j ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [spin, sq]

theorem planar_of_le {z D : ℂ} {r : ℝ} (hδ : 0 < δ) (h0 : z = 0 → r ≤ 0)
    (h : r * ‖z‖ ^ 2 ≤ (D * conj (z ^ 2)).re) : r ≤ planar δ z D := by
  have h1 : r ≤ ‖D‖ := by
    by_cases hz : z = 0
    · exact (h0 hz).trans (norm_nonneg _)
    · refine le_of_mul_le_mul_right (h.trans ?_) (by positivity)
      exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj, norm_pow])
  rw [planar, phase, loss, map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.div_ofReal_re,
    div_mul_eq_mul_div, ← add_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- Test the real covariance using the vector `-M j • e i + M i • e j`. -/
theorem plane_le {m : Fin N → ℝ} {G : Fin N → Fin N → ℝ} {r : ℝ}
    (hij : i ≠ j) (hs : G j i = G i j) (hδ : 0 < δ)
    (hr : ∀ u : Fin N → ℝ, ∑ a, u a * m a = 0 → form G u ≤ (∑ a, u a ^ 2) * r) :
    G i i + G j j - 2 * r ≤ planar δ (spin i j m) (tensor i j G) := by
  refine planar_of_le hδ (fun h0 => ?_) ?_
  · have he := spin_norm i j m
    rw [h0, norm_zero] at he
    have hl (a : Fin N) (ha : m a = 0) : G a a ≤ r := by
      have h1 := hr (fun b => if b = a then 1 else 0) (by simp [ha])
      simpa [form, ite_mul, mul_ite] using h1
    linarith [hl i (by nlinarith [sq_nonneg (m j)]), hl j (by nlinarith [sq_nonneg (m i)])]
  · let u (a : Fin N) := (if a = i then -m j else 0) + (if a = j then m i else 0)
    have h1 := hr u (by simp [u, add_mul, ite_mul, Finset.sum_add_distrib]; ring)
    have h2 : ∑ a, u a ^ 2 = m i ^ 2 + m j ^ 2 := by
      have he (a) : u a ^ 2 = (if a = i then m j ^ 2 else 0) + (if a = j then m i ^ 2 else 0) := by
        unfold u
        split_ifs <;> grind
      simp [he, Finset.sum_add_distrib, add_comm]
    have h3 : form G u =
        m j ^ 2 * G i i + m i ^ 2 * G j j - 2 * (m i * m j * G i j) := by
      simp only [form, u, add_mul, mul_add, ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, hs]
      ring
    rw [h3, h2] at h1
    rw [spin_norm]
    simp [spin, tensor, sq, Complex.mul_re, Complex.mul_im]
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
