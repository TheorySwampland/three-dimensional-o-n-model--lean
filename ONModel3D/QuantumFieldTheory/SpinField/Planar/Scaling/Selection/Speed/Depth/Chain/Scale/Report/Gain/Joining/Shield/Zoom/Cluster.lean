module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Stop at the first integral level covering the required diameter.
This avoids charging unused levels of the surrounding chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical

open Frontier.Letter.Physical
open Frontier.Letter.Physical.Ancestor

open Shield.Lattice (Space Archive Folder size size_pos size_strict size_later directory point
  Scene Query Choice folder ranks span capAt cap_home epoch)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Layer (Room Spot ScaleMap Issue)
open Layer.Issue (source)

variable {Y : Type} [DecidableEq Y] {m ℓ n d N k b r₀ R v m₀ a : ℕ}
    {α δ β c ε γ : ℝ} {o : Space}
    {L : Experiment.Layout m} {σ : Layer.Sensor L}
    (g : Scene L ℓ N v R o σ) (C : Choice R (ranks n R) m₀ α δ β)
    (mask : Issue L n → Prop) {I : Finset (Query L n ℓ N v R o)}
    {D : Archive Y} {V : Finset Y}

local notation "F₀" => folder C (Scene.positive g) (Scene.raised g) mask
local notation "M₀" => Scene.planAt g C mask k d
local notation "G₀" => Scene.mesh g mask
local notation "s₀" => span R (ranks n R) m₀



variable {S : Finset L.Index}
local notation "B₀" => min N (N+1-b)

structure Cluster (L : Experiment.Layout m) (ℓ N : ℕ) (S : Finset L.Index) (l : ℕ) : Prop where
  levels : ∀ x ∈ S, L.level x ≤ l
  diameter : ∀ x ∈ S, ∀ y ∈ S, dist (point L ℓ N x) (point L ℓ N y) ≤ size m ℓ N l

theorem coarse (hm : 0 < m) (t : ℕ) :
    ∃ q ≤ t, (t:ℝ) ≤ (width m:ℝ)^q ∧ (width m:ℝ)^q ≤ ((t:ℝ)+1)*width m := by
  have hw : 2 ≤ width m := by unfold width; omega
  have hu : t ≤ width m ^ t := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hw _)
  have he : ∃ q, t ≤ width m ^ q := ⟨t,hu⟩
  refine ⟨Nat.find he,Nat.find_min' he hu,by exact_mod_cast Nat.find_spec he,?_⟩
  have hh : width m ^ Nat.find he ≤ (t+1)*width m := by
    cases hh : Nat.find he with
    | zero =>
      rw [pow_zero]
      exact show 0 < (t+1)*width m by have := width_pos m; positivity
    | succ j =>
      have hj : width m ^ j < t := lt_of_not_ge (Nat.find_min he (by omega : j < Nat.find he))
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (by omega)
  exact_mod_cast hh

def goal (v R b : ℕ) := if b = 0 then 6*v else 4*R

theorem group (hp : Packed F₀ v s₀ I b (Scene.dueAt n R m₀)) (hs : Stops g mask S I) :
    ∃ q ≤ goal v R b, Cluster L ℓ N S (B₀+q) ∧
      size m ℓ N (B₀+q) ≤ size m ℓ N B₀ * ((goal v R b:ℝ)+1)*width m := by
  obtain ⟨q,hq,h₁,h₂⟩ := coarse g.positive (goal v R b)
  refine ⟨q,hq,⟨fun x hx => (below g C mask hp hs x hx).trans (Nat.le_add_right _ _),?_⟩,?_⟩
  · intro x hx y hy
    refine (diameter g C mask hp hs x hx y hy).trans ?_
    rw [size_later,mul_comm _ (size ..)]
    apply mul_le_mul_of_nonneg_left _ (size_pos ..).le
    by_cases he : b = 0 <;> simpa [goal,he] using h₁
  rw [size_later,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ (size_pos ..).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
