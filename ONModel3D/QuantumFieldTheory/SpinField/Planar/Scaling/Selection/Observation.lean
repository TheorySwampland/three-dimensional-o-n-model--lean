module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Pass from lattice Ward estimates to the speed bound on separated
coordinates. A common response per leg cancels against the reference
pair before any estimate of that response is taken. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation

open Critical NonGaussian Filter MeasureTheory
open Speed (spacing error)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {H : ℝ → ℝ} {β ξ r C : ℝ}

/-- The speed criterion can be checked entirely on mixed moments of the
probe-normalized lattice law. -/
theorem bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (i : Separate.Test) (hC : 0 ≤ C)
    (h : ∀ᶠ t in atTop, |response i p (law ν S (probeUnit ν S p) (spacing t))| ≤
      C * (H t + error β t)) :
    Speed.Bound H β (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))) := by
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, eventually_hasDerivAt hν hS hp] with t ht hd
  exact ⟨(hd i).differentiableAt, (hd i).deriv.symm ▸ ht⟩

/-- The box unit is uniformly comparable to the probe unit. The power
of the smoothing radius can depend on the observed word. -/
theorem bound_of_box (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (i : Separate.Test) (hC : 0 ≤ C) (hβξ : β < ξ) (hr : 0 < r)
    (h : ∀ᶠ t in atTop, |relative i p (boxLaw hν S t)| ≤ C * (H t + error ξ t ^ r)) :
    Speed.Bound H β (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))) := by
  obtain ⟨L, _, hL, _, hc⟩ := probe_comparable hν hS hp
  let z := varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg
  refine Speed.Bound.of_smoothing (div_nonneg hC (pow_pos hL i.n).le) hβξ hr ?_
  filter_upwards [h, eventually_pos hν hS hp, tendsto_spacing.eventually hc] with t ht hp' hc'
  have hd := hasDerivAt_frozen hS hp' z i
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv, abs_div, abs_of_pos (pow_pos (mul_pos (z (spacing t)).property hp') _),
    div_mul_eq_mul_div]
  exact div_le_div₀ ((abs_nonneg _).trans ht) ht (pow_pos hL _)
    (pow_le_pow_left₀ hL.le hc'.1 _)

private theorem cancel {M N m x y d J K B u v : ℝ} (hN : 0 < N)
    (hb : |m * M / (2 * N)| ≤ B) (hv : 0 ≤ v)
    (hx : |x - m * d * M - J| ≤ u) (hy : |y - 2 * d * N - K| ≤ u)
    (hj : |J - m * M / (2 * N) * K| ≤ v) :
    |x - m * M / (2 * N) * y| ≤ (1 + B) * (v + u) := by
  let c := m * M / (2 * N)
  have he : x - c * y =
      (x - m * d * M - J) - c * (y - 2 * d * N - K) + (J - c * K) := by
    unfold c
    field_simp
    ring
  change |x - c * y| ≤ _
  rw [he]
  have hcy : |c * (y - 2 * d * N - K)| ≤ B * u := by
    rw [abs_mul]
    exact mul_le_mul hb hy (abs_nonneg _) ((abs_nonneg _).trans hb)
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add hx hcy)) hj).trans ?_)
  linarith only [mul_nonneg ((abs_nonneg _).trans hb) hv]

/-- Two frozen lattice variations, with a common arbitrary contribution
per leg, suffice. Only the subtracted insertion has to be small. -/
theorem bound_of_ward (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (i : Separate.Test) (hC : 0 ≤ C) (hβξ : β < ξ) (hr : 0 < r) (hH : ∀ t, 0 ≤ H t)
    (d J K : ℝ → ℝ)
    (h : ∀ᶠ t in atTop, let μ := boxLaw hν S t
      |variation μ i.l i.f - i.n * d t * Separate.read i μ - J t| ≤ C * error ξ t ^ r ∧
      |variation μ (fun _ => 0) (fun _ : Fin 2 => p) - 2 * d t * variance μ p - K t| ≤
        C * error ξ t ^ r ∧
      |J t - (i.n * Separate.read i μ / (2 * variance μ p)) * K t| ≤ C * H t) :
    Speed.Bound H β (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))) := by
  obtain ⟨B, hB, hb⟩ := bounded_coefficient hν hS hp i
  refine bound_of_box hν hS hp i (C := (1 + B) * C) (by positivity) hβξ hr ?_
  filter_upwards [h, hb, eventually_pos hν hS hp] with t ht hb' hp'
  have hv : 0 < variance (boxLaw hν S t) p := by
    rw [boxLaw, variance_law ν hS]
    exact sq_pos_of_pos (mul_pos (Subtype.property _) hp')
  rw [relative, mul_assoc, mul_add C]
  exact cancel hv hb' (mul_nonneg hC (hH t)) ht.1 ht.2.1 ht.2.2

open Observation.Lattice (value motion value_eq motion_eq)

/-- Exact formula in terms of spin moments alone. In particular the cell
volumes introduced by differentiating the legs have canceled. -/
theorem hasDerivAt_lattice (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    {t : ℝ} (ht : 0 < probeNorm ν S p (spacing t)) (i : Separate.Test) :
    let a := spacing t
    let z := varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg
    let M := value ν a i.l i.f
    let N := value ν a (fun _ => 0) (fun _ : Fin 2 => p)
    let V := motion ν a i.l i.f
    let W := motion ν a (fun _ => 0) (fun _ : Fin 2 => p)
    HasDerivAt (fun s => Separate.read i (law ν S (probeUnit ν S p) (spacing s)))
      ((V - i.n * M / (2 * N) * W) / ((z a).val * probeNorm ν S p a) ^ i.n) t := by
  let z := varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg
  have hv : 0 < variance (boxLaw hν S t) p := by
    rw [boxLaw, variance_law ν hS]
    exact sq_pos_of_pos (mul_pos (z (spacing t)).property ht)
  have he (m M V W N : ℝ) (hN : 0 < N) :
      V - m * M / (2 * N) * W = V + m * 3 * M - m * M / (2 * N) * (W + 2 * 3 * N) := by
    field_simp
    ring
  dsimp only
  refine (hasDerivAt_frozen hS ht z i).congr_deriv ?_
  simp only [motion_eq _ _ hν hS, value_eq _ _ hν hS, Nat.cast_ofNat]
  exact congrArg (· / ((z (spacing t)).val * probeNorm ν S p (spacing t)) ^ i.n)
    (he _ _ _ _ _ hv)

/-- A Ward criterion on the original spin moments. Both insertion
estimators may be corrected by the same unrestricted scalar per leg.
No derivative of the box normalization is required. -/
theorem bound_of_lattice (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (i : Separate.Test) (hC : 0 ≤ C) (hβξ : β < ξ) (hr : 0 < r) (hH : ∀ t, 0 ≤ H t)
    (d J K : ℝ → ℝ)
    (h : ∀ᶠ t in atTop,
      let a := spacing t
      let M := value ν a i.l i.f
      let N := value ν a (fun _ => 0) (fun _ : Fin 2 => p)
      let V := motion ν a i.l i.f
      let W := motion ν a (fun _ => 0) (fun _ : Fin 2 => p)
      |V - i.n * d t * M - J t| ≤ C * error ξ t ^ r ∧
      |W - 2 * d t * N - K t| ≤ C * error ξ t ^ r ∧
      |J t - (i.n * M / (2 * N)) * K t| ≤ C * H t) :
    Speed.Bound H β (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))) := by
  refine bound_of_ward hν hS hp i hC hβξ hr hH (fun t => d t - 3) J K ?_
  filter_upwards [h] with t ht
  have he (m M V : ℝ) : V + m * 3 * M - m * d t * M = V - m * (d t - 3) * M := by ring
  simp only [motion_eq _ _ hν hS, value_eq _ _ hν hS, Nat.cast_ofNat, he] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation
