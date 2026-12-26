module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Zero.Move
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Geometry.Count
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Sided

/-! Positioning a translated front and its thin part inside a slab at twice the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory Terminal

variable {N : ℕ+} {β A ε η C₀ : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {R r : ℕ} {p : ℤ} {M : Mesh A R r p ε}

/-- A uniform bound at twice the radius is available by changing the
constant of the record before applying the cumulant estimates. -/
theorem twice (h : Setting β ν i j) (hη : 0 < η) (C₀ : ℝ) :
    ∃ C₁ : ℝ, ∀ {F : ℕ → Prop}, Late i j ν η C₁ F →
      Late i j ν η C₀ fun R => F (2*R) := by
  obtain ⟨C₁, R₀, _, hh⟩ := Source.record_multiple h.state h.ne
    (by positivity : 0 ≤ 1+η) C₀ (by decide : 1 ≤ 2)
  refine ⟨C₁, ?_⟩
  rintro F ⟨R₁, hR⟩
  exact ⟨max R₀ R₁, fun R hr hs => hR (2*R) (by omega)
    (hh R (le_of_max_le_left hr) hs)⟩

namespace Mesh

variable (M : Mesh A R r p ε)

/-- Fractional width after shifting the mirror into the doubled slab. -/
def thickness : ℝ := 2 * ((M.W:ℝ)/R)

theorem width_range : 1/((2*R:ℕ):ℝ) ≤ M.thickness ∧ M.thickness ≤ 1 := by
  have hw := Nat.cast_pos (α := ℝ) |>.mpr M.scales.W_pos
  have hr := Nat.cast_pos (α := ℝ) |>.mpr M.scales.radius
  have hs : 8*(M.W:ℝ) ≤ R := by exact_mod_cast M.scales.small
  have hw' := cast_one M.scales.W_pos
  unfold thickness
  push_cast
  constructor <;> field_simp <;> linarith

theorem thickness_pos : 0 < M.thickness := by
  have hw := Nat.cast_pos (α := ℝ) |>.mpr M.scales.W_pos
  have hr := Nat.cast_pos (α := ℝ) |>.mpr M.scales.radius
  unfold thickness
  positivity

theorem width_upper : M.thickness ≤ (r:ℝ)^(-(A-4)) := by
  have hr := Nat.cast_pos (α := ℝ) |>.mpr M.scales.r_pos
  have hw := Nat.cast_pos (α := ℝ) |>.mpr M.scales.W_pos
  have hR := Nat.cast_pos (α := ℝ) |>.mpr M.scales.radius
  have h₂ : (2:ℝ) ≤ r := by exact_mod_cast (by have := M.scales.order; omega : 2 ≤ r)
  have hg := inv_anti₀ (by positivity) M.scales.ratio_ge
  rw [inv_div, ← Real.rpow_neg hr.le] at hg
  rw [thickness]
  refine exp_mul M.scales.r_pos (h₂.trans_eq (Real.rpow_one _).symm) hg (by positivity) ?_
  linarith

theorem width_lower : (r:ℝ)^(-(A+2)) ≤ M.thickness := by
  have hr := Nat.cast_pos (α := ℝ) |>.mpr M.scales.r_pos
  have hw := Nat.cast_pos (α := ℝ) |>.mpr M.scales.first
  have hR := Nat.cast_pos (α := ℝ) |>.mpr M.scales.radius
  have hh := inv_anti₀ (by positivity) M.scales.ratio_le
  rw [inv_div, ← Real.rpow_neg hr.le] at hh
  rw [thickness]
  exact hh.trans ((div_le_div_of_nonneg_right (Nat.cast_le.mpr M.scales.le) hR.le).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num)))

theorem thin_move (x : ↥M.whole) : slide (1-p) x.val ∈ slab 1 M.thickness (2*R) := by
  have hx := mem_front₀.mp (M.whole_thin x.property)
  have hw := cast_one M.scales.W_pos
  have hr := Nat.cast_pos (α := ℝ) |>.mpr M.scales.radius
  refine slide_mem M.width_range.2 (by exact_mod_cast hx.2.2) (by omega) ?_
  have ht : ((x.val 0):ℝ) + ((1-p:ℤ):ℝ) ≤ 2*M.W + 1 := by
    exact_mod_cast (by omega : x.val 0 + (1-p) ≤ 2*(M.W:ℤ)+1)
  rw [thickness]
  push_cast
  rw [show 2*((M.W:ℝ)/R) * (2*R) = 4*M.W by field_simp; ring]
  push_cast at ht
  linarith

end Mesh

theorem front_move (hR : 1 ≤ R) (x : ↥(front₀ p 0 R R)) :
    slide (1-p) x.val ∈ slab 1 1 (2*R) := by
  have hx := mem_front₀.mp x.property
  refine slide_mem le_rfl (by exact_mod_cast hx.2.2) (by omega) ?_
  rw [one_mul]
  exact_mod_cast (by omega : x.val 0 + (1-p) ≤ ((2*R:ℕ):ℤ))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
