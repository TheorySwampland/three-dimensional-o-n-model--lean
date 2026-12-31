module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Equation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform reference prices for a bounded interval of shifts.
The constants can be fixed before the two small radii are chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real MeasureTheory Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Reference (threshold)
open Rigid.Special.Source.Reference renaming spread → spanBound

variable {F : Frame} {ν : State} {s v u d C B : ℝ}

theorem traceRadius_mono : Monotone traceRadius := by
  intro x y h
  exact min_le_min le_rfl
    (div_le_div_of_nonneg_right (exp_le_exp.mpr (sub_le_sub_right h 1)) (by norm_num))

theorem traceBudget_mono (hC : 0 ≤ C) (hd : 0 < d) (hs : s ≤ B) :
    traceBudget C s d ≤ traceBudget C B d := by
  have ha : spanBound s ≤ spanBound B :=
    add_le_add (exp_le_exp.mpr (by linarith only [hs] : s+1 ≤ B+1)) le_rfl
  have hb := Rigid.Special.Source.Reference.spread_pos s
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity : 0 ≤ C * (2*spanBound s/d))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha zero_le_two) hd.le) hC) 2) zero_le_two

theorem Reference.mono {w : Site} {n : ℕ} (h : F.Reference w n C) (hc : C ≤ B) :
    F.Reference w n B :=
  ⟨h.large,h.apart,h.positive,h.price.trans (mul_le_mul_of_nonneg_right hc h.positive.le)⟩

theorem traceBudget_inner (hu : 0 < u) (C B : ℝ) :
    traceBudget C B (u/64) = traceBudget C B 1 * 64^2 / u^2 := by
  unfold traceBudget
  field_simp

structure WindowPrice (ν : State) (C : ℝ) : Prop where
  positive : 0 < C
  reference : ∀ {F : Frame} {s v d : ℝ}, F.ν = ν → threshold 64 s ≤ F.t →
    |v| ≤ 1 → 0 < d → d ≤ traceRadius s → 2 ≤ d*exp F.t →
    F.Reference (F.tracePoint s v) ⌊d*exp F.t⌋₊ (traceBudget C s d)

theorem windowPrice (hν : IsFreeBoundaryState betaChi ν) : ∃ C, WindowPrice ν C := by
  obtain ⟨C,hC,h⟩ := reference_window hν
  exact ⟨C,hC,h⟩

theorem WindowPrice.interval (p : WindowPrice ν C) (hF : F.ν = ν)
    (ht : threshold 64 (-B) ≤ F.t) (hs : |s| ≤ B) (hv : |v| ≤ 1)
    (hd : 0 < d) (hm : d ≤ traceRadius (-B)) (hr : 2 ≤ d*exp F.t) :
    F.Reference (F.tracePoint s v) ⌊d*exp F.t⌋₊ (traceBudget C B d) ∧
    64*traceRadius (-B) ≤ ‖F.position (F.tracePoint s v)‖ ∧
    ‖F.position (F.tracePoint s v)‖ ≤ spanBound B := by
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  have ht' : threshold 64 s ≤ F.t :=
    (max_le_max le_rfl (sub_le_sub_left hl _)).trans ht
  have hx := tracePoint_bounds (F := F) ht' hv
  exact ⟨(p.reference hF ht' hv hd (hm.trans (traceRadius_mono hl)) hr).mono
    (traceBudget_mono p.positive.le hd hu),
    (mul_le_mul_of_nonneg_left (traceRadius_mono hl) (by norm_num : (0:ℝ) ≤ 64)).trans hx.1,
    hx.2.trans (add_le_add (exp_le_exp.mpr (by linarith only [hu] : s+1 ≤ B+1)) le_rfl)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
