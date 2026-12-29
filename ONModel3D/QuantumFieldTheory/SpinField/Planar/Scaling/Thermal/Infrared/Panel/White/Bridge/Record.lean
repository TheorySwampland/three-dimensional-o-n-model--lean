module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Transit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Arrival
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Reserve
import Mathlib.Tactic.Linarith

/-! A common random grid misses at most a prescribed power of
the full endpoint mass. Its ordinary samples have no prior pins. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Window.Ramp (Gap ball)
open Equator.Window.Ramp.Budget
open Equator.Window.Ramp.Budget.Plan.Scale (step sigma epsilon epsilon_le sigma_eq)

variable {α : ℝ} {J : ℕ}

theorem record (ht : Current.BoundedTwist) (ha : 0 < α) (ha' : α ≤ 1/8)
    (hf : Plan.Scale.step J ≤ epsilon α) (a : Plan.Reserve α J) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ (β : Length.Band) {R i : ℕ}
      (t : Power.Grid (XY.freeState β) R N) (g : Gap 0 R ∅),
      (R:ℝ)*m β ≤ 1 → t.r = 2^i → t.α = α → t.J = J →
      1/g.width ≤ N^a.γ → g.Q ⊆ ball 0 R 2 →
      Avoids β (t.law (t.U g ∅)) (t.A (t.U g ∅)) g.P g.Q N k := by
  have he : a.η ≤ 1 := by linarith only [a.distance,a.small]
  have hσ : sigma α (Plan.Scale.step J) / 2 ≤ 1 := by
    have h₁ : epsilon α ≤ 1 := by linarith only [ha',epsilon_le ha ha']
    have h₂ := mul_le_of_le_one_right (Plan.Scale.epsilon_pos ha).le (hf.trans h₁)
    linarith only [sigma_eq α (Plan.Scale.step J),h₁,h₂]
  filter_upwards [Transit.uniform ht a.time he a.transit k,
    Power.Arrival.crosses ht a.time (le_trans a.boundary (show
      sigma α (Plan.Scale.step J)/2/2 ≤ sigma α (Plan.Scale.step J)/2 by linarith only [a.wall,a.pos]))
      hσ a.width a.transit k, Geometry.exponential a.cost k] with N hp hc hz
  intro β R i t g hm hr hα hJ hw hq
  have hR : (R:ℝ) / 2^i = N := by simpa only [hr,Nat.cast_pow,Nat.cast_two] using t.ratio
  have hq' : g.Q ⊆ move 0 (box (2*R)) := by
    unfold ball at hq
    rw [show (2:ℝ)*R = ((2*R:ℕ):ℝ) by norm_num, Nat.floor_natCast] at hq
    exact hq
  have hb := (Length.in_band β.property).1.le
  refine Eventually.frequently ?_
  filter_upwards [eventually_ge_atTop (move (0 : Site) (box (2*R)))] with Λ hΛ
  have hσ' : t.σ = sigma α (Plan.Scale.step J) := by rw [Power.Grid.σ,hα,hJ]
  refine t.avoid_empty g hb (XY.freeState_free hb) ?_
    (hc β t g hm hr hσ' hw hq' (hp β g hm hR hw hΛ))
  rwa [hα]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge
