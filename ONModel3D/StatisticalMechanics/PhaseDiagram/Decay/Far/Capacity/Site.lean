module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity.Energy
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity.Green
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Partition
import Mathlib.Tactic

/-! The reading of a site outside a coordinate box by the spins of the box is at most the
energy of any function which is the Newton potential of the site near the box,
steep/capacity.md (1), the upper half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity

open Filter MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase
open Newton (Space laplacian continuous_laplacian)
open Tensor (point corner)
open Chain (sample cap source collar far bump sample_sum)
open Duration (Window window unit)
open Ratio (against)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {U : SpinConfiguration N → ℂ} {L : ℕ}

theorem against_sub (hU : Continuous U) (v w : Window) :
    against i j ν U (v - w) = against i j ν U v - against i j ν U w := by
  rw [Near.against_sum hU, Near.against_sum hU v, Near.against_sum hU w]
  exact Finsupp.sum_sub_index fun x a b => sub_mul _ _ _

theorem against_sample (hU : Continuous U) (R L : ℕ) (f : Space → ℝ) :
    against i j ν U (sample R L f) =
      ∑ x ∈ box (L * R), f (point R x) / (R:ℝ) ^ 3 * against i j ν U (unit x) := by
  rw [Near.against_sum hU, sample_sum (fun x a => a * against i j ν U (unit x)) fun _ => zero_mul _]

/-- The sign of a face of a box. -/
def sign (p : Fin 3 × Bool) : ℤ := if p.2 then 1 else -1

/-- The position of a face of a box. -/
def face (l u : Fin 3 → ℝ) (p : Fin 3 × Bool) : ℝ := if p.2 then u p.1 else -l p.1

/-- The height over a face of a box. -/
def height (l u : Fin 3 → ℝ) (p : Fin 3 × Bool) (x : Space) : ℝ := sign p * x p.1 - face l u p

theorem sign_eq (p : Fin 3 × Bool) : sign p = 1 ∨ sign p = -1 := by unfold sign; split_ifs <;> simp

theorem contDiff_height (l u : Fin 3 → ℝ) (p : Fin 3 × Bool) : ContDiff ℝ 2 (height l u p) :=
  (contDiff_const.mul (EuclideanSpace.proj p.1 : Space →L[ℝ] ℝ).contDiff).sub contDiff_const

theorem height_nonpos {l u : Fin 3 → ℝ} {x : Space} :
    (∀ p, height l u p x ≤ 0) ↔ ∀ k, l k ≤ x k ∧ x k ≤ u k := by
  constructor
  · intro h k
    have h1 := h (k, true)
    have h2 := h (k, false)
    simp only [height, sign, face, ite_true, Bool.false_eq_true, ite_false] at h1 h2
    push_cast at h1 h2
    constructor <;> linarith
  · rintro h ⟨k, s⟩
    have h1 := h k
    cases s <;> simp only [height, sign, face, ite_true, Bool.false_eq_true, ite_false] <;>
      push_cast <;> linarith

/-- The cut-off Newton potential of a site. -/
def pole (δ M : ℝ) (y x : Space) : ℝ := cap M (x - 0) * source δ (x - y)

theorem contDiff_pole {δ : ℝ} (hδ : 0 < δ) (M : ℝ) (y : Space) : ContDiff ℝ 2 (pole δ M y) :=
  (Chain.contDiff_shift (Chain.contDiff_cap M) 0).mul (Chain.contDiff_kernel hδ y)

/-- The collar of a site is the density of the function, up to the Laplacian of the
difference of both functions and up to the window at the large radius. -/
theorem collar_density {ψ : Space → ℝ} (hψ : ContDiff ℝ 2 ψ) {δ : ℝ} (hδ : 0 < δ) (M : ℝ) (y x : Space) :
    collar δ (x - y) = -(4 * Real.pi)⁻¹ * laplacian ψ x -
      (4 * Real.pi)⁻¹ * laplacian (fun x => pole δ M y x + (-1) * ψ x) x - far δ M y x := by
  rw [Tensor.laplacian_add_mul (contDiff_pole hδ M y) hψ, far]
  have h1 : laplacian (fun y_1 => cap M (y_1 - 0) * source δ (y_1 - y)) x =
      laplacian (pole δ M y) x := rfl
  rw [h1]
  ring

theorem abs_le_of_sq {T s a η : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (h : T ^ 2 ≤ s * (η * a)) :
    |T| ≤ √s * √a * √η := by
  refine (Real.abs_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul hs, mul_comm η, Real.sqrt_mul ha, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity
end
