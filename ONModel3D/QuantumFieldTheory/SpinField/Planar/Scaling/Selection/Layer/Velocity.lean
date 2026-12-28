module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Detection.Select
import Mathlib.Tactic.Linarith

/-! A fixed detector converts stationary signed responses of the finite cylinder table into speed estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer

open Asymptotics Filter Reference Meet.Detection Meet.Coupling
open scoped Classical Topology

variable {A X E F : Type*} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ℕ} {p q : ℕ → Letters A} {w ε : ℕ → ℝ}
    {R : Cylinders A F} {I : X →L[ℝ] E} {B : E →L[ℝ] F} {C : F →L[ℝ] F}
    {v : ℕ → X} {d : ℕ → F} {D : Detector A X}

def active (l : Filter ℕ) (w ε : ℕ → ℝ) : Filter ℕ :=
  l ⊓ 𝓟 {n | 2 * ε n ≤ w n}

theorem upper (D : Detector A X)
    (h : ∀ x, (fun n => entries (p n) D.sites x - entries (q n) D.sites x) =O[l] w) :
    (fun n => D.read (p n) - D.read (q n)) =O[l] w := by
  simp only [Detector.read,Detector.eval,← Finset.sum_sub_distrib,← sub_smul]
  refine IsBigO.fun_sum (A := fun x n =>
    (entries (p n) D.sites x - entries (q n) D.sites x) • D.test x) ?_
  intro x _
  exact (((ContinuousLinearMap.id ℝ ℝ).smulRight (D.test x)).isBigO_comp _ l).trans (h x)

theorem response (R : Cylinders A F) (D : Detector A X)
    (h : ∀ x, (fun n => entries (p n) D.sites x - entries (q n) D.sites x -
      R.read D.sites (d n) x) =o[l] w) :
    (fun n => D.read (p n) - D.read (q n) - R.operator D (d n)) =o[l] w := by
  simp only [Detector.read,R.operator_apply,Detector.eval,Cylinders.table,
    ← Finset.sum_sub_distrib,← sub_smul]
  refine IsLittleO.fun_sum (A := fun x n =>
    (entries (p n) D.sites x - entries (q n) D.sites x - R.read D.sites (d n) x) •
      D.test x) ?_
  intro x _
  exact (((ContinuousLinearMap.id ℝ ℝ).smulRight (D.test x)).isBigO_comp _ l).trans_isLittleO (h x)

omit [MeasurableSpace A] in
private theorem stationary_bound [CompleteSpace F] [FiniteDimensional ℝ X]
    (hc : ‖C‖ < 1) (hD : Separates I B C (R.operator D))
    (h : ∀ᶠ n in l, d n = B (I (v n)) + C (d n)) :
    ∃ K > (0:ℝ), ∀ᶠ n in l, ‖v n‖ ≤ K * ‖R.operator D (d n)‖ := by
  obtain ⟨J,e,hJ,he⟩ := stationary hc hD
  obtain ⟨K,hK,hk⟩ := e.toContinuousLinearMap.injective_iff_antilipschitz.mp e.injective
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with n hn
  have hz : d n - J (v n) = C (d n - J (v n)) := by
    rw [map_sub]
    conv_lhs => rw [hn,hJ,add_sub_add_left_eq_sub]
  have heq : d n = J (v n) := by
    apply sub_eq_zero.mp
    by_contra hne
    exact ((C.le_opNorm _).trans_lt
      (mul_lt_of_lt_one_left (norm_pos_iff.mpr hne) hc)).ne (congrArg norm hz.symm)
  rw [heq,he]
  exact ZeroHomClass.bound_of_antilipschitz e.toContinuousLinearMap hk _

/-- Only the fixed patterns of the selected detector are used. The lower bound is
restricted to times when the physical velocity dominates the background. -/
theorem velocity [CompleteSpace F] [FiniteDimensional ℝ X]
    (hc : ‖C‖ < 1) (hD : Separates I B C (R.operator D))
    (hw : ∀ᶠ n in l, 0 ≤ w n)
    (h : ∀ᶠ n in active l w ε, d n = B (I (v n)) + C (d n))
    (hv : ∃ c > (0:ℝ), ∀ᶠ n in active l w ε, c * (w n - ε n) ≤ ‖v n‖)
    (hu : ∀ x, (fun n => entries (p n) D.sites x - entries (q n) D.sites x) =O[l] w)
    (hr : ∀ x, (fun n => entries (p n) D.sites x - entries (q n) D.sites x -
      R.read D.sites (d n) x) =o[active l w ε] w) :
    (fun n => D.read (p n) - D.read (q n)) =O[l] w ∧
    ∃ a > (0:ℝ), ∀ᶠ n in l, 2 * ε n ≤ w n → a * w n ≤ ‖D.read (p n) - D.read (q n)‖ := by
  obtain ⟨K,hK,hk⟩ := stationary_bound hc hD h
  obtain ⟨c,hc',hν⟩ := hv
  have ha := half_pos (div_pos (half_pos hc') hK)
  refine ⟨upper D hu,_,ha,?_⟩
  have he := (response R D hr).bound ha
  filter_upwards [hw,eventually_inf_principal.mp hk,eventually_inf_principal.mp hν,
    eventually_inf_principal.mp he] with n hn hu' hv' he' hlarge
  have hl : c / 2 / K * w n ≤ ‖R.operator D (d n)‖ := by
    rw [div_mul_eq_mul_div,div_le_iff₀' hK]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hlarge hc'.le])
      ((hv' hlarge).trans (hu' hlarge))
  have hh := he' hlarge
  rw [Real.norm_of_nonneg hn,norm_sub_rev] at hh
  linarith only [hl,hh,norm_sub_norm_le (R.operator D (d n)) (D.read (p n) - D.read (q n))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer
end
