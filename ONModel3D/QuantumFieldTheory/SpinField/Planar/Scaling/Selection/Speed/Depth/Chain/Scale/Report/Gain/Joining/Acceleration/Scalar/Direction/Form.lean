module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction.Local

/-! Use the same complex neighborhood for all coordinates of one real analytic family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction

open Filter Metric
open scoped Classical Topology NNReal ENNReal
open Acceleration.Bundle (Sheet get repeatAlong)
variable {E F B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {V I : Type} {C b D γ L s r K : ℝ} {M : ℕ}

set_option maxHeartbeats 900000

variable {f : V × I → ℝ → E → F} {g : ℂ → Hull (Sheet (V × I) E) → Hull (Sheet (V × I) F)}

local notation "E₀" => Hull (Sheet I E)
local notation "F₀" => Hull (Sheet I F)
local notation "E₁" => Hull (Sheet (V × I) E)
local notation "F₁" => Hull (Sheet (V × I) F)

theorem analytic_local (v : V)
    (h : ∀ p ∈ ball (0:ℂ × E₁) s, AnalyticAt ℂ (Function.uncurry g) p)
    {x : ℂ × E₀} (hx : x ∈ ball 0 s) (hr : s ≤ r) :
    AnalyticAt ℂ (Function.uncurry (localForm v r f g)) x := by
  let A := (ContinuousLinearMap.id ℂ ℂ).prodMap (extend (duplicate E V I))
  have hh : A x ∈ ball (0:ℂ × E₁) s := by
    rw [mem_ball_zero_iff] at hx ⊢
    change ‖(x.1,extend (duplicate E V I) x.2)‖ < s
    rw [Prod.norm_def] at hx ⊢
    exact (max_le_max le_rfl (lift_le _)).trans_lt hx
  have ha : AnalyticAt ℂ A x := ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := ℂ × E₀)
    (F := ℂ × E₁) A x
  have hb : AnalyticAt ℂ (extend (select F V I v)) ((Function.uncurry g ∘ A) x) :=
    ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := F₁) (F := F₀) _ _
  have ht : AnalyticAt ℂ (Function.uncurry (projected v g)) x :=
    hb.comp ((h _ hh).comp ha)
  refine ht.congr ?_
  filter_upwards [isOpen_ball.eventually_mem hx] with y hy
  exact (local_at v r ((mem_ball_zero_iff.mp hy).trans_le hr)).symm

theorem forms [CompleteSpace F] (p : Cover f) (hg : Form (parallel f) g) :
    ∃ a > (0:ℝ), ∃ h : V → ℂ → E₀ → F₀,
      ∀ v, Form (parallel (fun i => f (v,i))) (h v) ∧
        (∀ x ∈ ball (0:ℂ × E₀) a, AnalyticAt ℂ (Function.uncurry (h v)) x) ∧
        ∀ z x, ‖(z,x)‖ < a → h v z x = projected v g z x := by
  obtain ⟨s,hs,hS⟩ := Metric.mem_nhds_iff.mp hg.analytic.eventually_analyticAt
  obtain ⟨r,hr,hR⟩ := real_form p hg
  refine ⟨min s r,lt_min hs hr,fun v => localForm v r f g,fun v => ?_⟩
  have hx := fun x (h : x ∈ ball (0:ℂ × E₀) (min s r)) =>
    analytic_local (f := f) v (fun _ hu => hS (ball_subset_ball (min_le_left ..) hu)) h
      (min_le_right s r)
  refine ⟨⟨hx 0 (mem_ball_self (lt_min hs hr)),hR v⟩,hx,fun z y hy => ?_⟩
  exact local_at v r (hy.trans_le (min_le_right ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction
end
