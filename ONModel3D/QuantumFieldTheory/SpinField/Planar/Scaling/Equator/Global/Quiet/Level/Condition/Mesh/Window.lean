module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Mesh.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Shell.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Turn.Decay
import Mathlib.Tactic.Linarith

/-! After choosing the mesh, a single volume threshold supplies the
weak-field boxes and the positive shells for any pair of sets in a
bounded physical window. Only the first set needs positive shells. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh

open Critical Filter MeasureTheory Finset StatisticalMechanics
open PhaseDiagram.Decay.Radial (rad mem_box_iff)
open Thermal.Reheat (distance)
open Equator.Window.Bridge (in_cube displacement)
open Equator.Prior.Sheet (cube_mono)
open Sphere.Barrier.Shell (Stock loss grow)
open Turn (Weak)
open Block (Suppressed)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : Spacing} {b κ u K k δ p : ℝ}
    {R N W n : ℕ}

theorem mem_distance {x : Site} (hκ : 0 ≤ κ) :
    x ∈ move 0 (box (distance a κ)) ↔ a.val * ‖x‖ ≤ κ := by
  have ha : 0 < a.val := a.property
  have hx : (rad x : ℝ) = ‖x‖ := by simpa using displacement x 0
  rw [in_cube,dist_zero_right,← hx,Nat.cast_le,distance,Nat.le_floor_iff (by positivity),
    hx,← div_eq_mul_inv,le_div_iff₀' ha]

theorem window (h : Radii a b u N R W n) (hk : 1 < k) (hδ : 0 ≤ δ) (hp : 0 ≤ p)
    (he : loss k ^ n ≤ p^2)
    (hv : ∀ V : Finset Site, ∀ᶠ Λ : Finset Site in atTop, ∀ x ∈ V,
      Stock ν K k δ (move (-x) Λ) W n) :
    ∀ᶠ Λ : Finset Site in atTop, ∀ {f : ↥Λ → ℝ} {m : ℝ} {P Q : Finset Site},
      0 ≤ f → P ∪ Q ⊆ move 0 (box N) →
      (∀ x ∈ P ∪ Q, ∀ i : ↥Λ, a.val * dist i.val x ≤ b → f i ≤ m) →
      (∀ x ∈ P, ∀ i : ↥Λ, a.val * dist i.val x ≤ b → δ ≤ f i) →
      (∀ x ∈ P, ∀ y ∈ Q, b ≤ a.val * dist x y) →
      (∀ c ∈ P ∪ Q, Weak f m R c) ∧
      (∀ x ∈ P, ∀ y ∈ Q, 12*(R:ℝ)+1 < dist x y) ∧
      ∀ x ∈ P, ∀ y ∈ Q, Suppressed f R x y p := by
  let D := 1024^n*W
  let V := (move 0 (box N)).biUnion fun x => move x (box (16*D))
  have ha : 0 < a.val := a.property
  have hD : 4*R+1 ≤ D := h.inside.trans (grow W n)
  have hD' : 4*(R:ℝ)+1 ≤ D := by exact_mod_cast hD
  have low {x i : Site} (hx : i ∈ move x (box (16*D))) : a.val * dist i x ≤ b := by
    refine (mul_le_mul_of_nonneg_left (in_cube.mp hx) ha.le).trans ?_
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact h.gap.le
  filter_upwards [hv V,eventually_ge_atTop V] with Λ hv' hΛ
  intro f m P Q hf ht hu hl hg
  have hroom {x : Site} (hx : x ∈ P ∪ Q) : move x (box (16*D)) ⊆ V :=
    fun _ hi => mem_biUnion.mpr ⟨x,ht hx,hi⟩
  have hs {x y : Site} (hx : x ∈ P) (hy : y ∈ Q) : 16*(D:ℝ) < dist x y :=
    lt_of_mul_lt_mul_left (h.gap.trans_le (hg x hx y hy)) ha.le
  refine ⟨fun x hx => ⟨(cube_mono (by omega)).trans ((hroom hx).trans hΛ),
    fun i hi => hu x hx i (low (cube_mono (by omega) hi))⟩,fun x hx y hy => ?_,?_⟩
  · linarith only [hD',hs hx hy,Nat.cast_nonneg (α := ℝ) R]
  intro x hx y hy
  have h₁ := hroom (mem_union_left _ hx)
  have h₂ := hroom (mem_union_right _ hy)
  exact suppressed h.block h.shell h.inside hk hδ hf hp he
    ((cube_mono (by omega)).trans (h₁.trans hΛ)) ((cube_mono (by omega)).trans (h₂.trans hΛ))
    (by change 4*(D:ℝ) ≤ _; linarith only [hs hx hy,Nat.cast_nonneg (α := ℝ) D])
    (fun i hi => hv' i (h₁ (cube_mono (by omega) hi)))
    (fun i hi => hl _ hx i (low (cube_mono (by omega) hi)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh
end
