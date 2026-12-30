module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Survey.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Approximating the symmetric bins and the harmonic
report simultaneously. The pointwise estimate is measured in the
normalized coordinates and also applies to the blank report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Fit

open MeasureTheory NonGaussian Critical StatisticalMechanics
open Recovery.Letter
open Piece (Row Heights slope slope_pos)
open Quantize (Plan)
open Restart.Symmetry (shifted shifted_distance)
open Bump (factor radius)
open Recovery.Layer.Match.Draw (variation variation_triangle)
open Recovery.Layer.Match.Stair (Region)
open UniqueCFT.Report (Law)

variable {q r l : ℕ} {m d : ℝ}
    {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]

theorem harmonic (P : Plan H (volume : Measure unitInterval)) (hm : 0 < m)
    (hq : 0 < q) (hr : 0 < r) (hd : 0 < d)
    (hp : Quantize.Shift.constant (Row q r) * (2*(P.m:ℝ))⁻¹ ≤ d) :
    ∃ (n : ℕ) (t : ℝ), 0 < t ∧ ∀ x : Piece.Vector q r,
      variation (Harmonic.rule (shifted P q r m) n t x)
        (Bump.channel (P.power (Piece.Index q)) r m x) ≤ d * (2 + ‖factor (radius q r) • x‖) := by
  let a := factor (radius q r)
  let U := Bump.channel (P.power (Piece.Index q)) r m
  have ha : 0 < a := Bump.factor_pos (Bump.radius_pos hq hr)
  have hu := Tag.bump_stable (P.power (Piece.Index q)) r hm
  obtain ⟨n,t,_,ht,h⟩ := Harmonic.approximate U hu.nonneg hu.bound (lt_min hd (mul_pos hd ha))
  refine ⟨n,t,ht,fun x => ?_⟩
  refine (variation_triangle _ (Harmonic.rule U n t x) _).trans
    ((add_le_add ((Survey.compare (Harmonic.trial n t x)
      (fun y => shifted P q r m (Harmonic.estimate t y))
      (fun y => U (Harmonic.estimate t y))).trans (Law.mean_le _ fun _ =>
        (shifted_distance P q r m _).trans hp)) (h x)).trans ?_)
  rw [norm_smul,Real.norm_of_nonneg ha.le]
  linarith only [min_le_left d (d*a),mul_le_mul_of_nonneg_right
    (min_le_right d (d*a)) (norm_nonneg x)]

def cost (q r : ℕ) (m d : ℝ) :=
  d * (3 + Fintype.card (Row q r × Fin 2) + slope q r m)

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)} {c i : Site}
    {P : Plan H (volume : Measure (Heights q))}
    {f : Row q r → RealTest} {R : Piece.Vector q r → Law (P.Alphabet (Row q r × Fin 2))}

theorem approximation (hν : IsFreeBoundaryState betaChi ν) (hm : 0 < m)
    (hd : 0 < d) (hd' : d ≤ 1)
    (h : ∀ x, variation (R x) (Bump.channel P r m x) ≤ d * (2 + ‖factor (radius q r) • x‖))
    (hμ : Region μ c l i)
    (hf : (∫ σ, ‖Piece.read ν c l q r i σ - Bump.read ν c l f i σ‖ ∂μ.toMeasure) ≤ d) :
    (∫ σ, variation (R (Bump.raw ν c l f i σ)) ((Draw.grid P ν c l r m).read σ i)
      ∂μ.toMeasure) ≤ cost q r m d := by
  let X := Piece.read ν c l q r i
  let Y := Bump.read ν c l f i
  have hx : Continuous X := Piece.continuous_read ..
  have hy : Continuous Y := Bump.continuous_read ..
  have hs := slope_pos q r hm
  have hi := (hx.norm.integrable_of_hasCompactSupport (μ := μ.toMeasure) (.of_compactSpace _))
  have hj := ((hx.sub hy).norm.integrable_of_hasCompactSupport
    (μ := μ.toMeasure) (.of_compactSpace _))
  have h₁ := ((integrable_const (2:ℝ)).add hi).const_mul d
  have h₂ := hj.const_mul (d + slope q r m)
  refine (integral_mono_of_nonneg (.of_forall fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (h₁.add h₂) (.of_forall fun σ => ?_)).trans ?_
  · have hc := h (Bump.raw ν c l f i σ)
    unfold Bump.channel at hc
    rw [Bump.normalize] at hc
    refine (variation_triangle _ (Piece.rule P r m (Y σ)) _).trans
      ((add_le_add hc (Piece.rule_le P hm (Y σ) (X σ))).trans ?_)
    change d * (2 + ‖Y σ‖) + _ ≤ d * (2 + ‖X σ‖) + (d + slope q r m) * ‖X σ - Y σ‖
    have hb : ‖Y σ‖ ≤ ‖X σ‖ + ‖X σ - Y σ‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (X σ) (X σ - Y σ)
    linarith only [mul_le_mul_of_nonneg_left hb hd.le]
  rw [integral_add' h₁ h₂,integral_const_mul,integral_const_mul,
    integral_add' (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Draw.read_moment hν hμ q r)) hd.le)
      (mul_le_mul_of_nonneg_left hf (add_nonneg hd.le hs.le))) ?_
  unfold cost
  linarith only [mul_le_mul_of_nonneg_right hd' hd.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Fit
end
