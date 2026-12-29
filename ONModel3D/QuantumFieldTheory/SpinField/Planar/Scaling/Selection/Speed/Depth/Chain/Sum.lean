module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single block size controls the weighted sums for every input
radius and every size of the discrepancy. No remainder is paid when
the conditional letter tables agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open Critical MeasureTheory Filter StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center)
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Prediction (gap)
open Thermal.Exclusion.Wall.Prediction (Pin)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Layer.Match

variable {ν : State} {α H C B z W ε : ℝ} {l m u : ℕ} {F : Observable} {w : Site → ℝ}

private theorem cutoff {P K : ℝ} (hP : 0 ≤ P) (hK : 0 ≤ K) (hα : 0 < α)
    (W : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ u : ℕ, 1 ≤ u ∧ 100*u ≤ width m ∧
      W^2 * (26 * P * ((1+(100*u:ℕ):ℝ)/(width m:ℝ)) + K * saving α (width m) u) ≤ ε := by
  let M := 100*P + K
  have hM : 0 ≤ M := by unfold M; positivity
  obtain ⟨N,hN,h⟩ := total_small (P := 1) 1 0 W 1 100 hM zero_le_one hα hε
  have h₁ : 100*P ≤ Recovery.Layer.Match.coefficient M 1 1 0 1 := by
    unfold Recovery.Layer.Match.coefficient nearCost M
    rw [Nat.cast_one]
    linarith only [hP,hK]
  have h₂ : K ≤ farCost M 1 1 := by unfold farCost M; linarith only [hP,hK]
  filter_upwards [h] with m hm
  let u := width m/N
  refine ⟨u,hm.1,(Nat.mul_le_mul_right u hN.le).trans (Nat.mul_div_le ..),?_⟩
  refine le_trans ?_ hm.2.2
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right h₂ (by unfold saving; positivity))
  rw [← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hh : 1+((100*u:ℕ):ℝ) ≤ 100 * (1+(u:ℝ)) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 26*P)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 26))
    (by positivity : (0:ℝ) ≤ 1 + u))
  ring

theorem coarse_square (g : Growth ν α C) (hH : 0 < H) (hp : Pin H) (W : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ {l : ℕ} {z B : ℝ} {F : Observable} {w : Site → ℝ},
      1 ≤ l → |Stair.multiplier ν m l z| ≤ 2 → Residual ν α l F B →
      (∀ i ∈ box m, |w i| ≤ W/(width m:ℝ)^3) →
      (∫ σ, blend (box m) w (sample l z F) σ ^ 2
        ∂(freeCube (reference (combine m l))).toMeasure) ≤ ε * B^2 := by
  have hn := nearFactor_nonneg hH C
  have hf := farFactor_nonneg H C
  filter_upwards [cutoff hn hf g.pos W hε,eventually_ge_atTop 1] with m hx hm
  obtain ⟨u,hu,hb,ht⟩ := hx
  have hw' : (width m:ℝ) = 2*(m:ℝ)+1 := by simp [width]
  intro l z B F w hl hz h hw
  have hs : 0 ≤ farFactor H C * B^2 * saving α (width m) u := by unfold saving; positivity
  have hc (i) : Continuous (sample l z F i) :=
    continuous_const.mul (h.continuous.comp (continuous_shift _))
  refine (normalized (d := 100*u) (by simpa only [hw'] using hw : ∀ i ∈ box m,
    |w i| ≤ W / (2*(m:ℝ)+1)^3) (fun i _ => hc i) (mul_nonneg hn (sq_nonneg B)) hs
    (fun i hi j hj hij => ?_) (fun i hi j hj hij =>
      h.far g hH hp hl hm hz hi hj hu hb hij.le)).trans ?_
  · rw [← hw']
    exact h.near g hH hp hl hm hz hi hj (hij.trans hb)
  rw [← hw']
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right ht (sq_nonneg B))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
end
