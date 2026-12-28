module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Definition.Euclidean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Window

/-! The two volume windows of `xy-cft/temperature/window.md`. Each has its
own critical axial unit, including when the law has weakened couplings.
The sample may also carry the two colours of bond variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

open MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open scoped ComplexConjugate

/-- Sites of the closed volume window at physical radius `t`. -/
def sites (t : ℝ) (n : ℕ) : Finset Site :=
  (box ⌈2 * t * n⌉₊).filter fun x => t * n / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * t * n

theorem mem_sites {t : ℝ} {n : ℕ} {x : Site} :
    x ∈ sites t n ↔ t * n / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * t * n := by
  rw [sites, Finset.mem_filter, Critical.mem_box_norm]
  exact ⟨And.right, fun h => ⟨h.2.trans (Nat.le_ceil _), h⟩⟩

/-- Neither endpoint uses any of the sites between the two wired surfaces. -/
theorem separated {B K n : ℕ} (h : Ring.Fits B K n) :
    (∀ x ∈ sites (Ring.inner B K) n, ‖x‖ < Ring.radius B K n) ∧
    (∀ x ∈ sites 1 n, (K : ℝ) * Ring.radius B K n < ‖x‖) := by
  refine ⟨fun _ hx => (mem_sites.mp hx).2.trans_lt h.inside, fun x hx => ?_⟩
  exact h.outside.trans_le (by simpa only [one_mul] using (mem_sites.mp hx).1)

/-- The volume factor uses the physical radius. Only the axial measurement
is taken at an integer distance. -/
def unit (t : ℝ) (n : ℕ) : ℝ :=
  (t * n) ^ 3 * Real.sqrt (Critical.Drop.axial (XY.freeState betaChi) ⌊t * n⌋₊)

theorem unit_pos {t : ℝ} {n : ℕ} (ht : 0 < t) (hn : 0 < n) : 0 < unit t n :=
  mul_pos (pow_pos (mul_pos ht (Nat.cast_pos.mpr hn)) _)
    (Real.sqrt_pos.mpr (free_axial_pos NonGaussian.Threshold.betaChi_pos _))

/-- The normalized complex magnetization `M_{t,n}`. -/
def magnetic (t : ℝ) (n : ℕ) (σ : SpinConfiguration 2) : ℂ :=
  (∑ x ∈ sites t n, phase (σ x)) / (unit t n : ℂ)

theorem magnetic_eq_of_eqOn {σ τ : SpinConfiguration 2} {t : ℝ} {n : ℕ}
    (h : Set.EqOn σ τ ↑(sites t n)) : magnetic t n σ = magnetic t n τ := by
  unfold magnetic
  rw [Finset.sum_congr rfl (fun x hx => congrArg phase (h (show x ∈ sites t n from hx)))]

theorem continuous_magnetic (t : ℝ) (n : ℕ) : Continuous (magnetic t n) := by
  unfold magnetic phase
  fun_prop

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Fourth-harmonic pairing of the two original, unwired endpoints. -/
def pairing (spin : Ω → SpinConfiguration 2) (P : ProbabilityMeasure Ω)
    (t : ℝ) (n : ℕ) : ℝ :=
  (∫ ω, magnetic t n (spin ω) ^ 4 * conj (magnetic 1 n (spin ω) ^ 4) ∂P.toMeasure).re

def eighth (spin : Ω → SpinConfiguration 2) (P : ProbabilityMeasure Ω)
    (t : ℝ) (n : ℕ) : ℝ :=
  ∫ ω, ‖magnetic t n (spin ω)‖ ^ 8 ∂P.toMeasure

theorem eighth_eq (spin : Ω → SpinConfiguration 2) (P : ProbabilityMeasure Ω)
    (t : ℝ) (n : ℕ) :
    eighth spin P t n = ∫ ω, ‖magnetic t n (spin ω) ^ 4‖ ^ 2 ∂P.toMeasure := by
  simp only [eighth, norm_pow, ← pow_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion
