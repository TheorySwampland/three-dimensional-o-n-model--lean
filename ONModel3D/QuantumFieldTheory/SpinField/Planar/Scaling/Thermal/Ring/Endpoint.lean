module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Endpoint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Axis

/-! Use the original spin windows on finite XY graphs. Wiring identifies
the two closed endpoint regions separately and leaves all intermediate
vertices free. The comparison uses the critical units on both graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Endpoint

open MeasureTheory StatisticalMechanics PhaseDiagram FixedCenter.Four Exclusion
open scoped ComplexConjugate

variable {Λ : Finset Site} {E : Type} [Fintype E]

/-- The spins outside the box are immaterial to a window contained in it. -/
def spin (Λ : Finset Site) (z : ↥Λ → Circle) : SpinConfiguration 2 :=
  fillRegion Λ XY.aligned ((XY.points ↥Λ).symm z)

theorem continuous_spin (Λ : Finset Site) : Continuous (spin Λ) :=
  (continuous_fill Λ XY.aligned).comp (XY.points ↥Λ).symm.continuous

theorem phase_spin (z : ↥Λ → Circle) {x : Site} (hx : x ∈ Λ) :
    phase (spin Λ z x) = (z ⟨x, hx⟩ : ℂ) := by
  rw [spin, fillRegion, dite_eq_left hx, IntegerCharge.Growth.phase_eq]
  change (XY.point (XY.point.symm (z ⟨x, hx⟩)) : ℂ) = _
  rw [Homeomorph.apply_symm_apply]

/-- The angular law before wiring. -/
def angles (g : NonGaussian.Bridge.Graph ↥Λ E) : ProbabilityMeasure (↥Λ → Circle) :=
  ⟨Word.law g.charge g.coupling, inferInstance⟩

/-- Fixed vertex set for every enclosing volume. The two extra indices
are the inner and outer roots. Unused indices have independent Haar angles. -/
abbrev Vertex (K R : ℕ) := Option (Option ↥(box (K * R)))

def root (K R : ℕ) (x : Site) : Vertex K R :=
  if ‖x‖ ≤ (R : ℝ) then none
  else if h : ‖x‖ < (K : ℝ) * R then
    some (some ⟨x, Critical.mem_box_norm.mpr (by rw [Nat.cast_mul]; exact h.le)⟩)
  else some none

theorem root_inside {x : Site} {R : ℕ} (K : ℕ) (hx : ‖x‖ < R) : root K R x = none :=
  ite_eq_left hx.le

theorem root_outside {x : Site} {K R : ℕ} (hK : 1 ≤ K) (hx : (K : ℝ) * R < ‖x‖) :
    root K R x = some none := by
  have hr : (R : ℝ) < ‖x‖ := lt_of_le_of_lt
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hK)) hx
  rw [root, ite_eq_right hr.not_ge, dite_eq_right hx.not_gt]

/-- Normalized harmonic at the two independently wired roots. -/
def harmonic (g : NonGaussian.Bridge.Graph ↥Λ E) (K R j : ℕ) : ℝ :=
  XY.fourier (identify g (fun x : ↥Λ => root K R x.val)).charge g.coupling
    ((XY.evaluation (none : Vertex K R) / XY.evaluation (some none)) ^ j)

theorem harmonic_bound (g : NonGaussian.Bridge.Graph ↥Λ E) (K R : ℕ) :
    harmonic g K R 1 ∈ Set.Icc 0 1 ∧
      harmonic g K R 4 ∈ Set.Icc 0 (harmonic g K R 1 ^ 4) := by
  unfold harmonic
  rw [pow_one]
  exact ⟨⟨XY.fourier_nonneg _ g.nonneg _, XY.Current.fourier_le_one _ _ _⟩,
    ⟨XY.fourier_nonneg _ g.nonneg _,
      harmonic_le_pow (identify g (fun x : ↥Λ => root K R x.val)) none (some none) 4⟩⟩

theorem magnetic_weight {t : ℝ} {n : ℕ} (hΛ : sites t n ⊆ Λ)
    {I : Type} {π : Site → I} {a : I} (hπ : ∀ x ∈ sites t n, π x = a) :
    HasWeight (fun x : ↥Λ => π x.val) a 4 (fun z => magnetic t n (spin Λ z) ^ 4) := by
  intro z θ
  have he : magnetic t n (spin Λ ((θ ∘ fun x : ↥Λ => π x.val) * z)) =
      magnetic t n (spin Λ z) * (θ a : ℂ) := by
    rw [magnetic, magnetic, div_mul_eq_mul_div, Finset.sum_mul]
    refine congrArg (· / (unit t n : ℂ)) <| Finset.sum_congr rfl fun x hx => ?_
    rw [phase_spin _ (hΛ hx), phase_spin _ (hΛ hx), Pi.mul_apply, Circle.coe_mul]
    simp only [Function.comp_apply, hπ x hx, mul_comm]
  exact (congrArg (· ^ (4 : ℕ)) he).trans (mul_pow _ _ _)

/-- The actual endpoint comparison for a finite free XY graph. The
couplings can already include any chosen weakening of the middle band. -/
theorem compare (g : NonGaussian.Bridge.Graph ↥Λ E) {K R n : ℕ} {t : ℝ} (hK : 1 ≤ K)
    (hi : sites t n ⊆ Λ) (ho : sites 1 n ⊆ Λ)
    (hx : ∀ x ∈ sites t n, ‖x‖ < R) (hy : ∀ x ∈ sites 1 n, (K : ℝ) * R < ‖x‖) :
    |pairing (spin Λ) (angles g) t n| ≤ harmonic g K R 4 *
      Real.sqrt (eighth (spin Λ) (angles g) t n) *
      Real.sqrt (eighth (spin Λ) (angles g) 1 n) := by
  have hF := magnetic_weight (π := root K R) hi (fun x h => root_inside K (hx x h))
  have hG := magnetic_weight (π := root K R) ho (fun x h => root_outside hK (hy x h))
  rw [pairing, eighth_eq, eighth_eq]
  exact (Complex.abs_re_le_norm _).trans <|
    pair_bound g (fun x : ↥Λ => root K R x.val) none (some none) 4
      (((continuous_magnetic t n).comp (continuous_spin Λ)).pow 4)
      (((continuous_magnetic 1 n).comp (continuous_spin Λ)).pow 4) hF hG

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Endpoint
