module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fence.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Length
import Mathlib.Tactic.Linarith

/-! Radius avoidance need only be performed once at angle zero.
Every angular translate uses the same radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fence

open Set Metric Real
open Exact (multiplier piece)
open Dome (origin radius)
open Twist.Fan (point angle width)
open Cell (envelope chartRadius)
open Refined.Clearance (Family)
open Refined.Dyadic (Original Spaced step)
open Refined.Piece (Edge edge)

variable {p q t u κ s a r : ℝ} {k N j n : ℕ} {z e : ℂ}
    {i : ℂ × ℝ} {b : Bool}

local notation "w" => Fan.width k N
local notation "e₀" => point (angle k N j)
local notation "R₀" => multiplier t
local notation "C₀" => origin q span w u t e₀
local notation "r₀" => radius span w u t
local notation "O" => ball C₀ r₀
local notation "A" => ball C₀ (r₀+u/256)
local notation "E" => piece k p q N j true b t
local notation "K" => support k N p q u t κ j
local notation "I₀" => Ioo (1:ℝ) 2

theorem same (hi : i ∈ K) : ∃ a ∈ support k N p q u t κ 0, a.2 = i.2 := by
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact ⟨_,Finset.mem_insert_self ..,rfl⟩
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),rfl⟩
  have he : ∃ a ∈ Circle.list k N 0 p q R₀, a.2 = i.2 := by
    rcases Finset.mem_union.mp hi with hi|hi
    · rcases Finset.mem_insert.mp hi with rfl|hi
      · exact ⟨_,Finset.mem_union.mpr (.inl (Finset.mem_insert_self ..)),rfl⟩
      rw [Finset.mem_singleton.mp hi]
      exact ⟨_,Finset.mem_union.mpr (.inl (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))),rfl⟩
    rcases Finset.mem_union.mp hi with hi|hi
    · exact ⟨i,Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl hi))),rfl⟩
    rcases i with ⟨y,r⟩
    exact ⟨(Complex.I,√(2:ℝ)),by simp [Circle.list,Circle.turns],(Circle.turns_radius hi).symm⟩
  obtain ⟨a,ha,h⟩ := he
  exact ⟨a,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha),h⟩

theorem prefix_edge (b : Bool) :
    Edge (Circle.list k N j p q R₀)
      (Fan.region p q (angle k N j + if b then w else 0)) := by
  refine Circle.region (Finset.subset_union_left.trans Finset.subset_union_right)
    (by simp [Circle.list,Circle.turns]) ?_
  cases b <;> simp [Circle.list,Circle.turns]

theorem leaf_edge (b : Bool) : Edge K (piece k p q N j true b t) := by
  have ha : Circle.list k N j p q R₀ ⊆ K :=
    (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  have hw : (e₀,R₀*w) ∈ K := ha (by simp [Circle.list,Circle.windows])
  exact (edge hw).inter ((prefix_edge b).mono ha)

theorem outer_edge (j : ℕ) : Edge (support k N p q u t κ j) (hood k N q u t j) :=
  edge (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))

theorem whole_edge (j : ℕ) : Edge (support k N p q u t κ j) (envelope κ) :=
  edge (Finset.mem_insert_self ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fence
end
