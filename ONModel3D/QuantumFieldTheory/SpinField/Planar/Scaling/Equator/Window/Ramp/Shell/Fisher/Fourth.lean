module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Full
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Estimate
import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fourth moments of the forecast control the positive log likelihood
of the new panel, retaining the same magnetic calibration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites coord coord_cont mem_observedSites)
open White (Tag labels)
open Bridge (tags panel table)
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos boxSum_pos)
open Window.Prediction (Profile)

variable {Λ S : Finset Site} {D : Finset Tag} {X M E C γ : ℝ} {R : ℕ}
    {ν : Channel.State} {I : Type} [Fintype I]

private theorem fourth_of_sixteen (A : Bridge.Channel ↥Λ I)
    (S : Finset ↥Λ) (x : ↥Λ) (i : Fin 2) :
    A.estimate (freeGraph betaChi_pos.le Λ) S (coord i x) 4 ^ 4 ≤
      A.estimate (freeGraph betaChi_pos.le Λ) S (coord i x) 16 := by
  let g := freeGraph betaChi_pos.le Λ
  let f := A.value g S (coord i x)
  have hi (k) := A.value_integrable g S (coord_cont i x) (Bridge.Channel.coord_bound i x) k
  have h₄ : Integrable (fun z => (f z ^ 4)^4) (A.joint g S).toMeasure := by
    simp only [← pow_mul]
    exact hi 16
  have h := ((by decide : Even 4).convexOn_pow (𝕜 := ℝ)).map_integral_le
    (continuous_pow 4).continuousOn isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _)
    (hi 4) h₄
  simpa only [← pow_mul, show 4*4 = (16:ℕ) from rfl, Bridge.Channel.estimate] using h

theorem forecast_fourth (a : Bridge.Calibration ν E C γ) (hm : 0 ≤ M)
    (A : Bridge.Channel ↥Λ I) (ha : ∀ j, 0 ≤ A.amp j)
    (hp : ∀ z, A.price z ≤ 4*M / boxSum ν R)
    {x : ↥Λ} (hx : move x.val (box (R+1)) ⊆ Λ)
    (hs : Disjoint S (move x.val (box R))) (i : Fin 2) :
    A.estimate (freeGraph betaChi_pos.le Λ) (observedSites Λ S) (coord i x) 4 ≤
      (factor E C γ * (1+M) * (boxSum ν R / ((R:ℝ)+1)^3))^2 := by
  let g := freeGraph betaChi_pos.le Λ
  let T := observedSites Λ S
  have he := zero_lt_one.trans_le a.one
  have ht := a.profile.tolerance_pos
  have hs' : ∀ y ∈ T, y.val ∉ move x.val (box R) :=
    fun y hy => disjoint_left.mp hs ((mem_observedSites ..).mp hy)
  let b := (4*M)*E^2
  have hp' (z) : A.price z ≤ b / (((R:ℝ)+1)^3 * (E * Window.Prediction.magnetic ν R)^2) := by
    rw [Window.Prediction.volume a.free]
    refine (hp z).trans_eq ?_
    unfold b
    rw [mul_comm (E^2), mul_div_mul_right _ _ (pow_ne_zero _ he.ne')]
  have hu := A.estimate_bound g T (by decide : Even 16) (coord_cont i x)
    (Bridge.Channel.coord_bound i x) (fun ξ =>
      Window.Prediction.at_precision ⟨betaChi_pos.le,le_rfl⟩ a.profile a.upper A T ξ hx hs' ha hp' i)
  have hm' := boxSum_pos a.free R
  have hf := factor_pos a
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
    ((fourth_of_sixteen A T x i).trans (hu.trans ?_))
  rw [← pow_mul, show 2*4 = (8:ℕ) by decide]
  let t := 4 * E^2 * C^2 / Profile.tolerance C γ
  have h : b * C^2 / Profile.tolerance C γ = M*t := by unfold b t; ring
  have hk := moment_scale (show 0 ≤ t by unfold t; positivity) hm
  rw [h, ← Window.Prediction.magnetic_sq a.free]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk
    (by positivity : 0 ≤ (4*C*C)^16)) (by positivity : 0 ≤ (E * Window.Prediction.magnetic ν R)^16)).trans_eq ?_
  unfold factor t
  ring


theorem panel_fourth (a : Bridge.Calibration ν E C γ) (Y : Panel) {Z : ℝ}
    (hx : 0 < X) (hz : 0 ≤ Z) (hm : 0 ≤ M) (hp : Z / X ≤ M / boxSum ν R)
    (hd : ∀ j ∈ D, j.1 ∈ Λ) (hw : Y.Fits Λ Z) (hv : Bridge.Limited D Z)
    (hc : ∀ x ∈ Y.support, move x (box (R+1)) ⊆ Λ)
    (ht : ∀ x ∈ Y.support, Disjoint S (move x (box R))) (j : ↥Y.support × Fin 2) :
    (panel Y X hw.1).amp j ^ 4 *
      ((table D X hd).join (panel Y X hw.1)).estimate (freeGraph betaChi_pos.le Λ)
        (observedSites Λ S) (coord j.2 ⟨j.1.val, hw.1 j.1.property⟩) 4 ≤
      (Z / X * (factor E C γ * (1+M) * (boxSum ν R / ((R:ℝ)+1)^3)))^2 := by
  let A := (table D X hd).join (panel Y X hw.1)
  have ha : ∀ i, 0 ≤ A.amp i := by intro i; cases i <;> exact Real.sqrt_nonneg _
  have hp' (z) : A.price z ≤ 4*M / boxSum ν R := by
    unfold A
    rw [Bridge.Channel.price_join]
    refine (add_le_add (Bridge.table_price hd hx hv z)
      (Bridge.panel_price Y _ hw.1 hx hz hw z)).trans ?_
    rw [mul_div_assoc]
    linarith only [hp]
  have hq := forecast_fourth a hm A ha hp' (x := ⟨j.1.val,hw.1 j.1.property⟩)
    (hc _ j.1.property) (ht _ j.1.property) j.2
  have h₁ : (panel Y X hw.1).amp j ^ 4 ≤ (Z / X)^2 := by
    simpa only [← pow_mul,show 2*2 = (4:ℕ) from rfl] using
      pow_le_pow_left₀ (sq_nonneg _) (Bridge.panel_sq Y X hw.1 hx hw j) 2
  rw [mul_pow (Z/X)]
  exact mul_le_mul h₁ hq (integral_nonneg fun _ => by positivity) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher
end
