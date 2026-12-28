module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Flow
import Mathlib.Tactic.Ring

/-! A single principalization chart, with one row for every reserved
table weight. All reference functions here are pulled back to the
chart. Only the analytic drift is multiplied by the constant J. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Selection.Path Filter Set

variable (ι X E : Type*) (T : ℝ → Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]

structure Frame where
  φ : (ι → ℝ) → E
  J : X →L[ℝ] E
  f : (ι → ℝ) → X
  Z : ∀ η, (ι → ℝ) → T η
  W : ∀ η, (ι → ℝ) → E →L[ℝ] T η
  D : (ι → ℝ) → E →L[ℝ] E

/-- The actual polynomials and the fields evaluated on them. -/
structure Moving where
  Y : ∀ η, E → T η
  g : E → E
  W : ∀ η, E → E →L[ℝ] T η
  D : E → E →L[ℝ] E

variable {ι X E T} [Fintype ι] [DecidableEq ι]
    {H σ : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {l : Filter σ} {α : ι →₀ ℕ} {y : ι → ℝ} {i : ι}
    {h : (ι → ℝ) → H} {r K : ℝ} {N : ℕ}

def Frame.b (F : Frame ι X E T) : (ι → ℝ) → E := F.J ∘ F.f

def Frame.flow (F : Frame ι X E T) (A : Moving E T) (y : ι → ℝ) (i : ι) : Flow E T where
  v := column F.φ y i
  velocity := speed F.φ y i
  drift := row F.φ F.b F.D A.g A.D y i
  table η := row F.φ (F.Z η) (F.W η) (A.Y η) (A.W η) y i

/-- Geometric and analytic inputs on the same ball. The two power
series have absolute majorants. Their vanishing orders are deduced
from the actual differentiated equations in Reads. -/
structure Regular (l : Filter σ) (F : Frame ι X E T) (h : (ι → ℝ) → H)
    (α : ι →₀ ℕ) (r K : ℝ) : Prop where
  principal : Principal h α r K
  control : ∀ z, ‖z‖ ≤ r → ContDiffAt ℝ 1 F.φ z
  derivative : ∀ z, ‖z‖ ≤ r → ‖fderiv ℝ F.φ z‖ ≤ K
  force : ∀ z, ‖z‖ ≤ r → ‖F.f z‖ ≤ K * ‖h z‖
  drift : ∀ z, ‖z‖ ≤ r → ContDiffAt ℝ 1 F.b z
  feedback : ∀ z, ‖z‖ ≤ r → ContinuousAt F.D z
  table : ∀ η ∈ Ioc (0 : ℝ) 1, ∀ z, ‖z‖ ≤ r → ContDiffAt ℝ 1 (F.Z η) z
  response : ∀ η ∈ Ioc (0 : ℝ) 1, ∀ z, ‖z‖ ≤ r → ContinuousAt (F.W η) z
  bound : ∀ η ∈ Ioc (0 : ℝ) 1, ∀ z, ‖z‖ ≤ r → ‖F.Z η z‖ ≤ K
  chart : ∀ η ∈ Ioc (0 : ℝ) 1, ∃ P Y g,
    Convergent (form F.φ (F.Z η) (F.W η)) Y r ∧
    Convergent (form F.φ F.b F.D) g r ∧
    factor Y r α 0 ≤ K ∧ factor g r α 1 ≤ K ∧ Reads l P F.J α Y g

namespace Regular

variable {F : Frame ι X E T} (R : Regular l F h α r K)
include R

theorem length (hN : α.degree ≤ N) (hy : ‖y‖ ≤ r) (hy' : ‖y‖ ≤ 1)
    (hs : Smallest α y i) :
    K * |y i| ≤ K * K ^ (N : ℝ)⁻¹ * ‖h y‖ ^ (N : ℝ)⁻¹ := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (R.principal.short hs hN hy hy') R.principal.constant

theorem zero (hy : ‖y‖ ≤ r) (hi : 0 < α i) :
    F.b (axis y i 0) = 0 := by
  have he := R.force _ ((axis_norm y i (left_mem_Icc.mpr zero_le_one)).trans hy)
  rw [R.principal.start hi hy, norm_zero, mul_zero, norm_le_zero_iff] at he
  rw [Frame.b, Function.comp_apply, he, map_zero]

theorem reference (hy : ‖y‖ ≤ r) (hi : 0 < α i)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖F.b (axis y i t)‖ ≤ ‖F.J‖ * (K * K ^ 2) * ‖h y‖ := by
  rw [mul_assoc, mul_assoc]
  exact (F.J.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((R.force _ ((axis_norm y i ht).trans hy)).trans
      (mul_le_mul_of_nonneg_left (R.principal.sublevel hi hy ht) R.principal.constant))
    (norm_nonneg _))

/-- The same choice of starting point, even on the zero set, works
for all rows and both kinds of defect. -/
theorem errors [l.NeBot] (A : Moving E T) (hy : ‖y‖ ≤ r) (hi : 0 < α i) :
    (∀ η ∈ Ioc (0 : ℝ) 1, (∫ t in (0 : ℝ)..1,
      ‖((F.flow A y i).table η).error t‖) ≤ K ^ 2 * ‖h y‖) ∧
    (∫ t in (0 : ℝ)..1, ‖(F.flow A y i).drift.error t‖) ≤ K ^ 2 * ‖y‖ * ‖h y‖ := by
  constructor
  · intro η hη
    obtain ⟨P, Y, g, hs, _, hc, _, hr⟩ := R.chart η hη
    have he := row_error (A.Y η) (A.W η) R.principal hy hi (Nat.zero_le 1)
      hs (hr.orders R.principal.active).1 hc
    rw [pow_zero, mul_one] at he
    exact he
  obtain ⟨P, Y, g, _, hs, _, hc, hr⟩ := R.chart 1 ⟨zero_lt_one, le_rfl⟩
  have he := row_error A.g A.D R.principal hy hi le_rfl
    hs (hr.orders R.principal.active).2 hc
  rw [pow_one] at he
  exact he

end Regular
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
