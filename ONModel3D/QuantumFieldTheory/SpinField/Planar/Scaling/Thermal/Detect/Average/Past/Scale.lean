module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Past.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exponents of the costs of stopped windows, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid.Past

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid
open Scaling.Equator.Window.Ramp.Budget.Plan.Grid.Past

variable {β : ℝ}

open Scale StatisticalMechanics

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N) {U V H x y : ℝ}

theorem separation_pos : 0 < separation t.α := by
  have h := margin_pos t.resolution.growth.pos
  unfold separation
  linarith

/-- The mesh width and the thin reserve. -/
theorem fine (hf : step t.J ≤ tolerance t.α) :
    0 < step t.J ∧ 0 < t.σ ∧ t.σ ≤ step t.J ∧ 128 * step t.J ≤ separation t.α := by
  have h₁ := t.resolution.narrow
  have h₂ := t.resolution.reserve
  refine ⟨t.resolution.width, h₂, ?_, ?_⟩
  · change sigma t.α (step t.J) ≤ step t.J
    linarith
  · unfold tolerance at hf
    linarith

theorem rise (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    y - x - step t.J ≤ Q ν t.r N y - Q ν t.r N x ∧
      Q ν t.r N y - Q ν t.r N x ≤ 3 / 2 * (y - x) + step t.J := by
  have h := t.resolution.increment hx hxy hy
  have ha := mul_nonneg t.resolution.growth.pos.le (sub_nonneg.mpr hxy)
  have h₁ := h.magnetic
  have h₂ := h.relative
  have h₃ := h.harmonic
  have h₄ := t.resolution.narrow
  have h₅ := t.resolution.reserve
  constructor <;> linarith

/-- The survival exponent dominates the magnetic one. -/
theorem lag (hU : 0 ≤ U) (hU' : U + t.σ ≤ 1) :
    Q ν t.r N (U + t.σ) - Scale.k t.α (Q ν t.r N) (D ν t.r N) U ≤ 5 * step t.J := by
  have hs : 0 < t.σ := t.resolution.reserve
  have h₁ := t.stop.toProfile.k_lower hU (by linarith)
  have h₂ := (rise t hU (le_add_of_nonneg_right hs.le) hU').2
  have h₃ : t.σ ≤ step t.J := by
    have h := t.resolution.narrow
    change 100 * t.σ < step t.J at h
    linarith
  have h₄ := mul_nonneg t.resolution.growth.pos.le hU
  have h₅ : slack t.α (step t.J) ≤ step t.J := by
    unfold slack
    have := mul_le_mul_of_nonneg_right t.resolution.growth.small t.resolution.width.le
    linarith [t.resolution.width]
  linarith

/-- The first margin on the whole interval before the stopping level. -/
theorem density (hx : 0 ≤ x) (hu : x ≤ t.height t.f) :
    t.δ - 3 + 3 * x - Q ν t.r N x ≤ -(64 * separation t.α) := by
  have h := (t.stop.margin_bound hx hu).1
  rw [margin_eq] at h
  have he := epsilon_pos t.resolution.growth.pos
  change d t.α (D ν t.r N) - 3 + 3 * x - Q ν t.r N x ≤ _
  linarith

/-- The cost of a boundary at the current level. -/
theorem boundary_exponent (hU : 0 ≤ U) (hg : U + separation t.α ≤ x) (hx : x ≤ 1)
    (hH : H = x + step t.J) (hu : H ≤ t.height t.f)
    (hf : step t.J ≤ tolerance t.α) :
    Q ν t.r N (U + t.σ) - Q ν t.r N (x - t.σ) ≤ -(separation t.α) + 4 * step t.J ∧
      t.δ - 3 + 3 * H - Scale.k t.α (Q ν t.r N) (D ν t.r N) U +
        (Q ν t.r N (U + t.σ) - Q ν t.r N (x - t.σ)) ≤ -(separation t.α) + 9 * step t.J := by
  obtain ⟨hh, hs, hsh, hsep⟩ := fine t hf
  have hp := separation_pos t
  have h₁ := (rise t (x := U + t.σ) (y := x - t.σ) (by linarith) (by linarith) (by linarith)).1
  refine ⟨by linarith, ?_⟩
  have h₂ := lag t hU (by linarith)
  have h₃ := (rise t (x := x - t.σ) (y := H) (by linarith) (by linarith)
    (hu.trans (t.height_le_one le_rfl))).2
  have h₄ := density t (x := H) (by linarith) hu
  linarith

/-- The cost of two stopped windows. The number y is the largest of the
two levels and the distance class, and x is the upper end of the class. -/
theorem pair_exponent (hU : 0 ≤ U) (hV : 0 ≤ V) (hy : y ≤ 1)
    (hy₁ : U + t.σ ≤ y) (hy₂ : V + t.σ ≤ y) (hx : 0 ≤ x) (hxy : x - step t.J ≤ y)
    (hxH : x ≤ H) (hu : H ≤ t.height t.f)
    (hg : separation t.α ≤ y - U + 3 * step t.J ∨ separation t.α ≤ y - V + 3 * step t.J)
    (hf : step t.J ≤ tolerance t.α) :
    let E := (Q ν t.r N (U + t.σ) - Q ν t.r N y) + (Q ν t.r N (V + t.σ) - Q ν t.r N y)
    let u := -Scale.k t.α (Q ν t.r N) (D ν t.r N) U
    let v := -Scale.k t.α (Q ν t.r N) (D ν t.r N) V
    E ≤ -(separation t.α) + 17 * step t.J ∧
      t.δ - 3 + 3 * x + u + E ≤ -(separation t.α) + 17 * step t.J ∧
      t.δ - 3 + 3 * x + v + E ≤ -(separation t.α) + 17 * step t.J ∧
      (t.δ - 3 + 3 * H + u) + (t.δ - 3 + 3 * x + v) + E ≤ -(separation t.α) + 17 * step t.J := by
  intro E u v
  obtain ⟨hh, hs, hsh, hsep⟩ := fine t hf
  have hp := separation_pos t
  have h₁ := (rise t (x := U + t.σ) (y := y) (by linarith) hy₁ hy).1
  have h₂ := (rise t (x := V + t.σ) (y := y) (by linarith) hy₂ hy).1
  have h₃ := lag t hU (hy₁.trans hy)
  have h₄ := lag t hV (hy₂.trans hy)
  have hT := hu.trans (t.height_le_one le_rfl)
  have h₅ : Q ν t.r N x - Q ν t.r N y ≤ 5 / 2 * step t.J := by
    rcases le_total x y with h | h
    · linarith [(rise t hx h hy).1]
    · linarith [(rise t (x := y) (y := x) (by linarith) h (hxH.trans hT)).2]
  have h₆ := (rise t hx hxH hT).2
  have h₇ := density t hx (hxH.trans hu)
  have h₈ := density t (hx.trans hxH) hu
  simp only [E, u, v]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hg with h | h <;> linarith
  · linarith
  · linarith
  · linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid.Past
end
