module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation

/-! Newton covariance would make the transverse response grow
quadratically in the source strength on two fixed separated windows.
The six-face comparison then forces divergence of the standard
curvature along every sequence realizing that field. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter MeasureTheory
open Planar.Current (standardCurvature BoundedTwist)

variable {D : ℝ} {P : FieldLaw 2} {b : ℕ → Band} {u : ℕ → ℕ}

/-- The source strength can be chosen after the target curvature.
Its value remains fixed throughout both limiting procedures. -/
theorem Newton.diverges (h : InWindow D P) (hn : Newton P) (hu : Tendsto u atTop atTop)
    (hl : HasFieldLimit atTop (fun i => row (b i) (u i)) P) :
    Tendsto (fun i => standardCurvature (2 ^ u i)) atTop atTop := by
  obtain ⟨f,g,hs,hpos⟩ := Newton.windows h hn
  have ht := (tendsto_pow_atTop (α := ℝ) (by decide : (2 : ℕ) ≠ 0)).atTop_mul_const hpos
  have hj : ∀ᶠ i in atTop, 2 ≤ (2 : ℕ) ^ u i :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)).comp hu).eventually
      (eventually_ge_atTop 2)
  refine tendsto_atTop.mpr fun C => ?_
  obtain ⟨t,ht,he⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (ht.eventually (eventually_gt_atTop (6 * C)))).exists
  by_contra hf
  refine he.not_ge (Newton.covariance_le h hn hl ?_)
  refine ((not_eventually.mp hf).and_eventually hj).mono fun i hi => ?_
  have hw : 0 ≤ ∫ ω, Newton.weight f g t ω ∂(row (b i) (u i)).toMeasure :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  exact (Newton.row_bound hs (b i) hi.2 ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (not_le.mp hi.1).le (by norm_num)) hw)

/-- A bound on the standard critical cylinders suffices for every
mass window and every varying sequence of temperatures. -/
theorem InWindow.not_newton_of_bounded_twist (h : InWindow D P) (hb : BoundedTwist) :
    ¬ Newton P := by
  intro hn
  obtain ⟨C,_,hc⟩ := hb
  obtain ⟨b,u,hu,hm,hl⟩ := h
  have hd := Newton.diverges (D := D) ⟨b,u,hu,hm,hl⟩ hn hu hl
  obtain ⟨i,hi⟩ := (hd.eventually (eventually_gt_atTop C)).exists
  exact hi.not_ge (hc (2 ^ u i) (Nat.succ_le_of_lt (by positivity)))

theorem upper_of_bounded_twist (hb : BoundedTwist) :
    ∃ δ B : ℝ, 0 < δ ∧ Upper D (2 - δ) B :=
  upper_of_not_newton fun _ h => h.not_newton_of_bounded_twist hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
