module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Fourth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Prediction.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Estimate
import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fourth moments of the forecast control the positive log likelihood
of the new panel, retaining the same magnetic calibration, in every
row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Fisher

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell Scaling.Equator.Window.Ramp.Shell.Fisher

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites coord coord_cont mem_observedSites)
open White (Tag labels)
open Bridge (tags panel table)
open NonGaussian (boxSum)
open NonGaussian.Threshold (boxSum_pos)
open Window.Prediction (Profile)

variable {Λ S : Finset Site} {D : Finset White.Tag} {X M E C γ : ℝ} {R : ℕ}
    {ν : Channel.State} {I : Type} [Fintype I]

variable [Coupling β] in
private theorem fourth_of_sixteen (A : Bridge.Channel ↥Λ I)
    (S : Finset ↥Λ) (x : ↥Λ) (i : Fin 2) :
    A.estimate (NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ) S (NonGaussian.Bridge.Prediction.coord i x) 4 ^ 4 ≤
      A.estimate (NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ) S (NonGaussian.Bridge.Prediction.coord i x) 16 := by
  let g := NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ
  let f := A.value g S (NonGaussian.Bridge.Prediction.coord i x)
  have hi (k) := A.value_integrable g S (NonGaussian.Bridge.Prediction.coord_cont i x) (Bridge.Channel.coord_bound i x) k
  have h₄ : Integrable (fun z => (f z ^ 4)^4) (A.joint g S).toMeasure := by
    simp only [← pow_mul]
    exact hi 16
  have h := ((by decide : Even 4).convexOn_pow (𝕜 := ℝ)).map_integral_le
    (continuous_pow 4).continuousOn isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _)
    (hi 4) h₄
  simpa only [← pow_mul, show 4*4 = (16:ℕ) from rfl, Bridge.Channel.estimate] using h

variable [Coupling β] in
theorem forecast_fourth (a : Bridge.Calibration β ν E C γ) (hmass : (R:ℝ) * Thermal.m β ≤ 1)
    (hm : 0 ≤ M)
    (A : Bridge.Channel ↥Λ I) (ha : ∀ j, 0 ≤ A.amp j)
    (hp : ∀ z, A.price z ≤ 4*M / NonGaussian.boxSum ν R)
    {x : ↥Λ} (hx : move x.val (box (R+1)) ⊆ Λ)
    (hs : Disjoint S (move x.val (box R))) (i : Fin 2) :
    A.estimate (NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ) (NonGaussian.Bridge.Prediction.observedSites Λ S) (NonGaussian.Bridge.Prediction.coord i x) 4 ≤
      (Fisher.factor E C γ * (1+M) * (NonGaussian.boxSum ν R / ((R:ℝ)+1)^3))^2 := by
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (sq_nonneg _) ?_
  rw [← pow_mul, show 2*4 = (8:ℕ) by decide]
  exact (fourth_of_sixteen (β := β) A _ x i).trans (forecast_sixteen a hmass hm A ha hp hx hs i)

variable [Coupling β] in
theorem panel_fourth (a : Bridge.Calibration β ν E C γ) (Y : Panel) {Z : ℝ}
    (hx : 0 < X) (hz : 0 ≤ Z) (hm : 0 ≤ M) (hp : Z / X ≤ M / NonGaussian.boxSum ν R)
    (hmass : (R:ℝ) * Thermal.m β ≤ 1)
    (hd : ∀ j ∈ D, j.1 ∈ Λ) (hw : Y.Fits Λ Z) (hv : Bridge.Limited D Z)
    (hc : ∀ x ∈ Y.support, move x (box (R+1)) ⊆ Λ)
    (ht : ∀ x ∈ Y.support, Disjoint S (move x (box R))) (j : ↥Y.support × Fin 2) :
    (Bridge.panel Y X hw.1).amp j ^ 4 *
      ((Bridge.table D X hd).join (Bridge.panel Y X hw.1)).estimate (NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ)
        (NonGaussian.Bridge.Prediction.observedSites Λ S) (NonGaussian.Bridge.Prediction.coord j.2 ⟨j.1.val, hw.1 j.1.property⟩) 4 ≤
      (Z / X * (Fisher.factor E C γ * (1+M) * (NonGaussian.boxSum ν R / ((R:ℝ)+1)^3)))^2 := by
  let A := (Bridge.table D X hd).join (Bridge.panel Y X hw.1)
  have ha : ∀ i, 0 ≤ A.amp i := by intro i; cases i <;> exact Real.sqrt_nonneg _
  have hp' (z) : A.price z ≤ 4*M / NonGaussian.boxSum ν R := by
    unfold A
    rw [Bridge.Channel.price_join]
    refine (add_le_add (Bridge.table_price hd hx hv z)
      (Bridge.panel_price Y _ hw.1 hx hz hw z)).trans ?_
    rw [mul_div_assoc]
    linarith only [hp]
  have hq := forecast_fourth a hmass hm A ha hp' (x := ⟨j.1.val,hw.1 j.1.property⟩)
    (hc _ j.1.property) (ht _ j.1.property) j.2
  have h₁ : (Bridge.panel Y X hw.1).amp j ^ 4 ≤ (Z / X)^2 := by
    simpa only [← pow_mul,show 2*2 = (4:ℕ) from rfl] using
      pow_le_pow_left₀ (sq_nonneg _) (Bridge.panel_sq Y X hw.1 hx hw j) 2
  rw [mul_pow (Z/X)]
  exact mul_le_mul h₁ hq (integral_nonneg fun _ => by positivity) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Fisher
end
