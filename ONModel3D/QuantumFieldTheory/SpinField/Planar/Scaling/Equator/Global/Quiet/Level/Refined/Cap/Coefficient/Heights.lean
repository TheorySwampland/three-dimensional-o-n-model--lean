module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Radius.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Radius.Inside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Radius
import Mathlib.Tactic.Linarith

/-! A fixed outer chart has at most countably many exceptional radii. Injectivity of the disk radius carries this exceptional set back to the height parameter of each of the two principal entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient

open Filter Set Metric
open Loop.Time
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Twist
open Refined.Cell (envelope chartRadius InteriorExact)
open scoped Topology Pointwise
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {G : Ground H}
    {τ : ℕ → ℝ} {V : Filter Light.Index} {κ u r : ℝ}

theorem placed_one (M : Set ℂ → VonNeumannAlgebra H) : placed M 1 = M := by
  funext A
  change M ((1:ℝ) • A) = M A
  rw [one_smul]

theorem radius_injective (hr : 0 < r) : InjOn (fun u => Fan.radius u r) (Ioi 0) := by
  intro u hu v _ he
  change Fan.radius u r = Fan.radius v r at he
  have hm := Fan.radius_height (u := v) hr
  rw [← he] at hm
  exact mul_left_cancel₀ two_ne_zero (mul_right_cancel₀
    (Fan.radius_mem hu hr).1.ne' ((Fan.radius_height hr).trans hm.symm))

def GoodHeight (M : Set ℂ → VonNeumannAlgebra H) (κ u : ℝ) : Prop :=
  Target M κ 0 (Fan.radius u 1) ∧ Target M κ 0 (Fan.radius u 2)

variable [TopologicalSpace.SeparableSpace H]

theorem exceptional (q : Lower.Source G τ V) (hd : Cell.Dilates G)
    (hk : κ ∈ Ioo (1:ℝ) 2) (hr : 0 < r) :
    {u ∈ Ioi (0:ℝ) | ¬ Target (planeNet G.net) κ 0 (Fan.radius u r)}.Countable := by
  have hb := Radius.inside q hd 0 0 (chartRadius κ)
  refine MapsTo.countable_of_injOn (f := fun u => Fan.radius u r) ?_
    ((radius_injective hr).mono fun _ h => h.1) hb
  rintro u ⟨hu,h⟩
  obtain ⟨hs,h₁⟩ := Fan.radius_mem hu hr
  have hp : Fan.radius u r < chartRadius κ := by linarith only [h₁,Cell.chart_large hk]
  refine ⟨⟨hs,by rw [dist_self,sub_zero]; exact hp⟩,fun hi => h ?_⟩
  refine ⟨hk,hs,?_,?_,hi,Radius.disk q hd (Cell.chart_pos hk) hs (ball_subset_ball hp.le)⟩
  · rw [dist_self,add_zero]
    exact h₁.trans one_lt_two
  exact ball_subset_ball (h₁.le.trans (le_add_of_nonneg_right (Physical.gap_one hk).pos.le))

theorem heights (q : Lower.Source G τ V) (hd : Cell.Dilates G)
    (hk : κ ∈ Ioo (1:ℝ) 2) :
    {u ∈ Ioi (0:ℝ) | ¬ GoodHeight (planeNet G.net) κ u}.Countable := by
  refine ((exceptional q hd hk one_pos).union (exceptional q hd hk two_pos)).mono ?_
  rintro x ⟨hx,h⟩
  by_cases h₁ : Target (planeNet G.net) κ 0 (Fan.radius x 1)
  · exact .inr ⟨hx,fun h₂ => h ⟨h₁,h₂⟩⟩
  exact .inl ⟨hx,h₁⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
