module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.System
import Mathlib.Tactic.Linarith

/-! One choice of all right inverses solves every weighted
problem. Only the transverse estimate on each forward operator
has to be checked in the spatial norms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

variable {m : ℕ} {X : Fin (m+1) → Type*} [∀ i, Fintype (X i)]
    {V : Fin (m+1) → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ C : ℝ}

namespace System

variable {s : System V X E Z C}

structure Control (s : System V X E Z C) (ρ : ℝ) : Prop where
  one : 1 ≤ C
  positive : 0 < ρ
  small : ρ ≤ 1
  margin : 4 * gain C ^ 2 * ρ ≤ 1/2
  read : ∀ i, ‖s.Q i‖ ≤ C
  insert : ∀ i, ‖s.S i‖ ≤ C
  input : ‖s.J‖ * 2 ≤ C
  high : ∀ (j : Fin m) x, s.Q j.castSucc x = 0 → ‖s.A j x‖ ≤ C * ρ^3 * ‖x‖
  evaluate : ∀ z i x, s.W z i (s.Q i x) = s.Q i (s.P z i x)
  represent : ∀ z i y, s.P z i (s.S i y) = s.S i (s.W z i y)
  start : ∀ z y, s.P z 0 (s.J y) = s.J (s.W z 0 y)
  spatial : ∀ z (j : Fin m) x, s.Q j.castSucc x = 0 →
    ‖s.P z j.succ (s.A j x)‖ ≤ C * ρ^3 * ‖s.P z j.castSucc x‖

namespace Control

variable (h : s.Control ρ)
include h

theorem stable : Stable s.chain ρ C := by
  have hρ := Real.norm_of_nonneg h.positive.le
  refine ⟨⟨h.one,h.positive.ne',hρ.le.trans h.small,h.read,h.insert,?_,
    fun j => (s.back j).small,?_⟩,by rw [hρ]; exact h.margin⟩
  · intro i
    change ‖s.B i‖ ≤ C
    cases i using Fin.cases with
    | zero => exact s.first.cost.trans h.input
    | succ j => rw [B_succ]; exact (s.back j).lift
  intro j x hx
  rw [hρ]
  exact h.high _ _ hx

theorem action (z : Z) (i : Fin (m+1)) :
    conjugate (s.W z i) (s.P z i) (s.B i) = s.B i := by
  apply invariant
  cases i using Fin.cases with
  | zero => exact s.first.commute _ _ (h.evaluate z 0) (h.start z)
  | succ j =>
    rw [B_succ]
    exact (s.back j).localize z

theorem error (z : Z) :
    ‖conjugate (s.W z 0) (s.P z 0) (s.J - s.chain.B 0)‖ ≤
      ‖s.J‖ * (‖1 - (s.Q 0).comp s.J‖ * 2) := by
  rw [← difference,invariant _ _ (h.start z)]
  change ‖s.J - conjugate (s.W z 0) (s.P z 0) (s.B 0)‖ ≤ _
  rw [h.action z 0]
  exact s.error

theorem weighted (z : Z) : Stable (reweight (s.P z) (s.W z) s.chain) ρ C := by
  have hc := h.stable
  refine ⟨⟨hc.one,hc.unit,hc.small,?_,?_,?_,fun j => (s.back j).weighted z,?_⟩,hc.margin⟩
  · intro i
    change ‖conjugate (s.P z i) (s.W z i) (s.Q i)‖ ≤ C
    rw [invariant _ _ (h.evaluate z i)]
    exact h.read i
  · intro i
    change ‖conjugate (s.W z i) (s.P z i) (s.S i)‖ ≤ C
    rw [invariant _ _ (h.represent z i)]
    exact h.insert i
  · intro i
    change ‖conjugate (s.W z i) (s.P z i) (s.B i)‖ ≤ C
    rw [h.action z i]
    exact hc.lift i
  intro j x hx
  obtain ⟨y,rfl⟩ := (s.P z j.castSucc).surjective x
  change conjugate (s.P z j.castSucc) (s.W z j.castSucc) (s.Q j.castSucc) _ = 0 at hx
  change ‖conjugate (s.P z j.castSucc) (s.P z j.succ) (s.A j) _‖ ≤ _
  rw [intertwine] at hx ⊢
  rw [Real.norm_of_nonneg h.positive.le]
  exact h.spatial z j y ((s.W z _).injective (hx.trans (map_zero _).symm))

end Control

end System

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
