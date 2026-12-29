module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ.Pair
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Readings on arbitrarily thin tubes around an axis

A thin reading is seen in every tube around a fixed segment of the last axis.
Rotations about this axis and the reflections keep this class. The pairing of
a thin reading with its reflection depends on the displacement only through
two rotated copies placed along the normal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ

open Critical MeasureTheory QFTInfra.Foundation
open Recovery.Strong.Magnetic (info info_le info_mono)
open QFTInfra.WightmanAxiom (JointDistribution)
open Scaling.Transformation.Similarity (rigid_apply)

variable {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {F G Z : Field 2 → ℝ} {R h r θ : ℝ}

/-- The tube of half-width h around the segment of half-length R. -/
def tube (R h : ℝ) : Set (Point 2) := {x | |x 0| < h ∧ |x 1| < h ∧ |x 2| < R}

/-- A bounded centered reading seen in every tube. -/
structure Thin (μ : FieldLaw 2) (R : ℝ) (Z : Field 2 → ℝ) : Prop where
  seen : ∀ h, 0 < h → Measurable[info (tube R h)] Z
  bound : ∀ ω, |Z ω| ≤ 1
  mean : ∫ ω, Z ω ∂μ.toMeasure = 0

theorem Thin.measurable (hZ : Thin μ R Z) : Measurable Z :=
  (hZ.seen 1 one_pos).mono (info_le _) le_rfl

theorem Thin.memLp (hZ : Thin μ R Z) (g : Move) :
    MemLp (fun ω => Z (g.act ω)) 2 μ.toMeasure :=
  .of_bound (hZ.measurable.comp g.continuous_act.measurable).aestronglyMeasurable 1
    (.of_forall fun _ => hZ.bound _)

theorem Move.act_refl {g : Move} (he : ∀ x, g.point x = x) (ω : Field 2) : g.act ω = ω := by
  refine (Move.act_eq (h := shift 0) (fun x => ?_) ω).trans ?_
  · rw [he, shift_point, add_zero]
  · refine ContinuousLinearMap.ext fun f => congrArg ω (SchwartzMap.ext fun x => ?_)
    refine (rigid_apply _ _ _ f x).trans (congrArg f ?_)
    exact (shift_point 0 x).trans (add_zero x)

theorem Move.act_comm {g h g' h' : Move} (he : ∀ x, g.point (h.point x) = g'.point (h'.point x))
    (ω : Field 2) : g.act (h.act ω) = g'.act (h'.act ω) := by
  refine ContinuousLinearMap.ext fun f => congrArg ω (SchwartzMap.ext fun x => ?_)
  exact (rigid_apply _ _ _ _ x).trans ((rigid_apply _ _ _ f _).trans ((congrArg f (he x)).trans
    ((rigid_apply _ _ _ _ x).trans (rigid_apply _ _ _ f _)).symm))

theorem Setting.invariant (hs : Setting μ M W) (g : Move) (hF : Measurable F) :
    ∫ ω, F (g.act ω) ∂μ.toMeasure = ∫ ω, F ω ∂μ.toMeasure := by
  have hp := hs.preserving g
  have h := integral_map hp.measurable.aemeasurable (μ := μ.toMeasure) (f := F)
    hF.aestronglyMeasurable
  rw [hp.map_eq] at h
  exact h.symm

theorem Thin.turn (hs : Setting μ M W) (hZ : Thin μ R Z) (θ : ℝ) :
    Thin μ R fun ω => Z ((turn θ).act ω) where
  seen h hh := by
    refine Move.act_local (hZ.seen (h / 2) (half_pos hh)) fun x hx => ?_
    rw [turn_point] at hx
    obtain ⟨h₀, h₁, h₂⟩ := hx
    change |Real.cos θ * x 0 - Real.sin θ * x 1| < h / 2 at h₀
    change |Real.sin θ * x 0 + Real.cos θ * x 1| < h / 2 at h₁
    have hc := Real.abs_cos_le_one θ
    have hn := Real.abs_sin_le_one θ
    have hone := Real.sin_sq_add_cos_sq θ
    have hmul {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| < h / 2) : |a * b| < h / 2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans_lt hb
    refine ⟨?_, ?_, h₂⟩
    · have he : x 0 = Real.cos θ * (Real.cos θ * x 0 - Real.sin θ * x 1) +
          Real.sin θ * (Real.sin θ * x 0 + Real.cos θ * x 1) := by
        linear_combination (-(x 0)) * hone
      rw [he]
      linarith only [abs_add_le (Real.cos θ * (Real.cos θ * x 0 - Real.sin θ * x 1))
        (Real.sin θ * (Real.sin θ * x 0 + Real.cos θ * x 1)), hmul hc h₀, hmul hn h₁]
    · have he : x 1 = Real.cos θ * (Real.sin θ * x 0 + Real.cos θ * x 1) -
          Real.sin θ * (Real.cos θ * x 0 - Real.sin θ * x 1) := by
        linear_combination (-(x 1)) * hone
      rw [he]
      linarith only [abs_sub (Real.cos θ * (Real.sin θ * x 0 + Real.cos θ * x 1))
        (Real.sin θ * (Real.cos θ * x 0 - Real.sin θ * x 1)), hmul hc h₁, hmul hn h₀]
  bound _ := hZ.bound _
  mean := (hs.invariant (Germ.turn θ) hZ.measurable).trans hZ.mean

/-- A thin reading moved into the half space. -/
theorem Thin.half (hZ : Thin μ R Z) (hr : 0 < r) :
    Half μ 0 fun ω => Z ((shift ![-r, 0, 0]).act ω) where
  local_info := Move.act_local (hZ.seen r hr) fun x hx => by
    rw [shift_point] at hx
    have h : |x 0 + -r| < r := hx.1
    change 0 < x 0
    linarith only [(abs_lt.mp h).1]
  memLp := hZ.memLp _

/-- Moving both readings by r lengthens the displacement by twice r. -/
theorem Setting.cross_shift (hs : Setting μ M W) (hF : Measurable F) (hG : Measurable G)
    (r a b : ℝ) : cross μ 0 (fun ω => F ((shift ![-r, 0, 0]).act ω))
      (fun ω => G ((shift ![-r, 0, 0]).act ω)) ![a, b, 0] = cross μ 0 F G ![a + 2 * r, b, 0] := by
  have hm : Measurable fun ω => F ((mirror 0).act ω) *
      G ((shift (-![a + 2 * r, b, 0])).act ω) :=
    (hF.comp (mirror 0).continuous_act.measurable).mul
      (hG.comp (shift _).continuous_act.measurable)
  rw [cross, cross, ← hs.invariant (shift ![r, 0, 0]) hm]
  refine integral_congr_ae (.of_forall fun ω => congrArg₂ (fun u v => F u * G v)
    (Move.act_comm (fun x => ?_) ω) (Move.act_comm (fun x => ?_) ω))
  · rw [shift_point, shift_point]
    ext k
    rw [Pi.add_apply, mirror_point, mirror_point]
    fin_cases k <;> simp
    ring
  · simp only [shift_point]
    ext k
    fin_cases k <;> simp
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ
end
