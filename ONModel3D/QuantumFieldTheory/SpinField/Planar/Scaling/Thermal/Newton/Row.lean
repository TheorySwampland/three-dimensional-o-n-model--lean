module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Gaussian
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Moment
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Symmetry

/-! Internal symmetry and pressure estimates in a moving mass window.
Each inequality is applied before the temperature is changed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open OrderedPhase QFTInfra.Foundation

variable {D : ℝ} {P : FieldLaw 2}

/-- The fixed row admits all moments. This permits applying the existing
single-state bounds in its own box normalization. -/
private theorem row_limit (b : Band) (j : ℕ) :
    HasFieldLimit atTop (fun _ : ℕ => row b j) (row b j) := by
  have hi (n : ℕ) (f : Fin n → SpinTest 2) :
      Integrable (fun ω : Field 2 => ∏ i, ω (f i)) (row b j).toMeasure :=
    (isLatticeField _).integrable _ _ (continuous_product f)
  exact ⟨tendsto_const_nhds, fun n f => ⟨hi n f, fun _ => hi n f, tendsto_const_nhds⟩⟩

theorem InWindow.centered (h : InWindow D P) (f : SpinTest 2) :
    (∫ ω, ω f ∂P.toMeasure) = 0 := by
  obtain ⟨b, u, _, _, hl⟩ := h
  have ht := (hl.2 1 fun _ => f).2.2
  simp only [mixedMoment, Fin.prod_univ_one] at ht
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr fun i => ?_)
  exact ((isLatticeField _).integral_zero (input (b i)).reflected.stationary
    (magnetization_free (XY.freeState_free (in_band (b i).property).1.le))
    (Decay.Flat.mesh (u i)) f).symm

theorem InWindow.pair_direction (h : InWindow D P) (v : SpinSpace 2) (f g : RealTest) :
    (∫ ω, ω (directionTest v f) * ω (directionTest v g) ∂P.toMeasure) =
      ‖v‖ ^ 2 * ∫ ω, ω (componentTest 0 f) * ω (componentTest 0 g) ∂P.toMeasure := by
  obtain ⟨b, u, _, _, hl⟩ := h
  refine tendsto_nhds_unique_of_eventuallyEq
    (NonGaussian.Ratio.tendsto_pair hl (directionTest v f) (directionTest v g))
    ((NonGaussian.Ratio.tendsto_pair hl (componentTest 0 f) (componentTest 0 g)).const_mul _)
    (.of_forall fun k => ?_)
  exact Decay.Flat.pair_direction (a := fun _ => Decay.Flat.mesh (u k))
    (z := varianceUnit _ (input (b k)).positive.twoPoint_nonneg) (input (b k)).symmetric
    (row_limit (b k) (u k)) 0 v f g

/-- Dominate a signed test by a positive compact window, and control
all its even moments by the variance of that same window. -/
theorem InWindow.even_le (h : InWindow D P) (i : Fin (2 : ℕ+)) (f g : RealTest)
    (hg : HasCompactSupport (⇑g)) (hd : ∀ x, |f x| ≤ g x) (m : ℕ) :
    (∫ ω, ω (componentTest i f) ^ (2 * m) ∂P.toMeasure) ≤
      2 * (4 * Real.exp 1 * m) ^ m * (∫ ω, ω (componentTest i g) ^ 2 ∂P.toMeasure) ^ m := by
  obtain ⟨b, u, _, _, hl⟩ := h
  have ht (r : ℕ) (w : RealTest) := (hl.2 r (fun _ => componentTest i w)).2.2
  simp only [mixedMoment, Fin.prod_const] at ht
  refine le_of_tendsto_of_tendsto' (ht (2*m) f) (((ht 2 g).pow m).const_mul _) fun k => ?_
  have hi := input (b k)
  have hrow : HasFieldLimit atTop (fun _ : ℕ => (XY.freeState (b k)).map
      (fun σ => multiplier (b k) (u k) • fluctuation 0 (scale (u k)) σ))
      (row (b k) (u k)) := row_limit _ _
  have hab := Flat.abs_mixedMoment_le hi.positive hrow (fun _ : Fin (2*m) => i)
    (fun _ => f) (fun _ => g) (fun _ => hg) (fun _ => hd)
  have hn (w : RealTest) :
      0 ≤ ∫ ω, ω (componentTest i w) ^ (2*m) ∂(row (b k) (u k)).toMeasure :=
    integral_nonneg fun _ => (even_two_mul m).pow_nonneg _
  simp only [mixedMoment, Fin.prod_const, abs_of_nonneg (hn _)] at hab
  exact hab.trans (Flat.even_moment_le hi.symmetric hi.reflected.stationary hi.pressure
    hrow i g hg (fun x => (abs_nonneg _).trans (hd x)) m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
