module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Prediction.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Layout
import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local second moments of predicted spins, in every row. -/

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

theorem factor_pos (a : Bridge.Calibration β ν E C γ) : 0 < Fisher.factor E C γ := by
  have he := zero_lt_one.trans_le a.one
  have hc := zero_lt_one.trans_le a.constant
  have ht := a.tolerance_pos
  unfold Fisher.factor
  positivity

private theorem moment_scale {x : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ M) :
    (8 * (1 + (M*x)^2))^4 ≤ (3 * (1+x) * (1+M))^8 := by
  have hl : 8 * (1 + (M*x)^2) ≤ (3 * (1+x) * (1+M))^2 := by
    refine le_trans (b := (3 * (1 + M*x))^2) ?_
      (pow_le_pow_left₀ (by positivity) (by nlinarith only [hx,hm]) 2)
    nlinarith only [mul_nonneg hm hx, sq_nonneg (M*x)]
  exact (pow_le_pow_left₀ (by positivity) hl 4).trans_eq (pow_mul _ 2 4).symm

variable [Coupling β] in
private theorem second_of_sixteen (A : Bridge.Channel ↥Λ I)
    (S : Finset ↥Λ) (x : ↥Λ) (i : Fin 2) :
    A.estimate (NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ) S (NonGaussian.Bridge.Prediction.coord i x) 2 ^ 8 ≤
      A.estimate (NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ) S (NonGaussian.Bridge.Prediction.coord i x) 16 := by
  let g := NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ
  let f := A.value g S (NonGaussian.Bridge.Prediction.coord i x)
  have hi (k) := A.value_integrable g S (NonGaussian.Bridge.Prediction.coord_cont i x) (Bridge.Channel.coord_bound i x) k
  have h₈ : Integrable (fun z => (f z ^ 2)^8) (A.joint g S).toMeasure := by
    simp only [← pow_mul]
    exact hi 16
  have h := ((by decide : Even 8).convexOn_pow (𝕜 := ℝ)).map_integral_le
    (continuous_pow 8).continuousOn isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _)
    (hi 2) h₈
  simpa only [← pow_mul, show 2*8 = (16:ℕ) from rfl, Bridge.Channel.estimate] using h

variable [Coupling β] in
theorem forecast_sixteen (a : Bridge.Calibration β ν E C γ) (hmass : (R:ℝ) * Thermal.m β ≤ 1) (hm : 0 ≤ M)
    (A : Bridge.Channel ↥Λ I) (ha : ∀ j, 0 ≤ A.amp j)
    (hp : ∀ z, A.price z ≤ 4*M / NonGaussian.boxSum ν R)
    {x : ↥Λ} (hx : move x.val (box (R+1)) ⊆ Λ)
    (hs : Disjoint S (move x.val (box R))) (i : Fin 2) :
    A.estimate (NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ) (NonGaussian.Bridge.Prediction.observedSites Λ S) (NonGaussian.Bridge.Prediction.coord i x) 16 ≤
      (Fisher.factor E C γ * (1+M) * (NonGaussian.boxSum ν R / ((R:ℝ)+1)^3))^8 := by
  let g := NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ
  let T := NonGaussian.Bridge.Prediction.observedSites Λ S
  have he := zero_lt_one.trans_le a.one
  have ht := a.tolerance_pos
  have hs' : ∀ y ∈ T, y.val ∉ move x.val (box R) :=
    fun y hy => disjoint_left.mp hs ((NonGaussian.Bridge.Prediction.mem_observedSites ..).mp hy)
  let b := (4*M)*E^2
  have hp' (z) : A.price z ≤ b / (((R:ℝ)+1)^3 * (E * Window.Prediction.magnetic ν R)^2) := by
    rw [Window.Prediction.volume a.free]
    refine (hp z).trans_eq ?_
    unfold b
    rw [mul_comm (E^2), mul_div_mul_right _ _ (pow_ne_zero _ he.ne')]
  obtain ⟨G,hG,harm,hR⟩ := a.window R hmass
  rw [← hR] at hp'
  have hu := A.estimate_bound g T (by decide : Even 16) (NonGaussian.Bridge.Prediction.coord_cont i x)
    (Bridge.Channel.coord_bound i x) (fun ξ =>
      Detect.Window.Prediction.at_precision ⟨(coupling_pos β).le,coupling_le β⟩ hG harm A T ξ hx hs' ha hp' i)
  rw [hR] at hu
  refine hu.trans ?_
  let t := 4 * E^2 * C^2 / Prediction.Profile.tolerance C γ
  have h : b * C^2 / Prediction.Profile.tolerance C γ = M*t := by unfold b t; ring
  have hk := moment_scale (show 0 ≤ t by unfold t; positivity) hm
  rw [h, ← Window.Prediction.magnetic_sq a.free]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk
    (by positivity : 0 ≤ (4*C*C)^16)) (by positivity : 0 ≤ (E * Window.Prediction.magnetic ν R)^16)).trans_eq ?_
  unfold Fisher.factor t
  ring

variable [Coupling β] in
theorem second (a : Bridge.Calibration β ν E C γ) (hmass : (R:ℝ) * Thermal.m β ≤ 1) (hm : 0 ≤ M)
    (A : Bridge.Channel ↥Λ I) (ha : ∀ j, 0 ≤ A.amp j)
    (hp : ∀ z, A.price z ≤ 4*M / NonGaussian.boxSum ν R)
    {x : ↥Λ} (hx : move x.val (box (R+1)) ⊆ Λ)
    (hs : Disjoint S (move x.val (box R))) (i : Fin 2) :
    A.estimate (NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ) (NonGaussian.Bridge.Prediction.observedSites Λ S) (NonGaussian.Bridge.Prediction.coord i x) 2 ≤
      Fisher.factor E C γ * (1+M) * (NonGaussian.boxSum ν R / ((R:ℝ)+1)^3) := by
  have hf := factor_pos a
  have hy := Row.boxSum_pos a.free R
  exact le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity)
    ((second_of_sixteen (β := β) A _ x i).trans (forecast_sixteen a hmass hm A ha hp hx hs i))

variable [Coupling β] in
/-- All true pins and old white readings can be split between the
target and the conditioning record. The measured panel can overlap
the old one in space if its labels are fresh. -/
theorem finite (a : Bridge.Calibration β ν E C γ) (σ : SpinConfiguration 2)
    (Y : Panel) {Z : ℝ} (hx : 0 < X) (hz : 0 ≤ Z)
    (hm : 0 ≤ M) (hp : Z / X ≤ M / NonGaussian.boxSum ν R) (hmass : (R:ℝ) * Thermal.m β ≤ 1)
    (hd : ∀ j ∈ D, j.1 ∈ Λ) (hw : Y.Fits Λ Z) (hv : Bridge.Limited D Z)
    (he : Disjoint D (Bridge.tags Y)) (hs : S ⊆ Λ)
    {U V : Finset Label} (h : U ∪ V = White.labels S D)
    (hc : ∀ x ∈ Y.support, move x (box (R+1)) ⊆ Λ)
    (ht : ∀ x ∈ Y.support, Disjoint S (move x (box R))) :
    cmi (White.H (volumeLaw β Λ 0 σ) X) U V Y.read ≤
      Y.support.card * (Z / X) * (Fisher.factor E C γ * (1+M) *
        (NonGaussian.boxSum ν R / ((R:ℝ)+1)^3)) := by
  have hf := factor_pos a
  have hy := Row.boxSum_pos a.free R
  refine panel_le σ Y hd hw.1 he hs h (by positivity) hx hw fun j => ?_
  refine second a hmass hm _ (fun i => ?_) (fun z => ?_) (hc _ j.1.property) (ht _ j.1.property) j.2
  · cases i <;> exact Real.sqrt_nonneg _
  rw [Bridge.Channel.price_join]
  refine (add_le_add (Bridge.table_price hd hx hv z)
    (Bridge.panel_price Y _ hw.1 hx hz hw z)).trans ?_
  rw [mul_div_assoc]
  linarith only [hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Fisher
end
