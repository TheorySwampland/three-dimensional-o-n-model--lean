module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! At any depth, the combined child graph belongs to the global terminal
chart. Recenter in one step from each fine center to the terminal mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading

open Finset Network.Flow
open Atlas (Cell)
open Spherical.Projection
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Registration
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {n b m d : ℕ} {g O : Graph}
    {x : Cell (n*b)} {t : Finset (Cell (n*b))}

local notation "σ" => (1/((n*b:ℕ):ℝ))
local notation "ρ" => (1/(n:ℝ))
local notation "r₀" => (1/(m:ℝ))

set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 100000

structure Window (M : Model F) (m n b : ℕ) : Prop where
  pos : 0 < m
  scale : 4 ≤ b
  wide : 4 ≤ M.radius
  room : M.radius * (1/(m:ℝ)) ≤ 1
  multiple : m ∣ n

namespace Window

variable (w : Window M m n b)
include w

theorem parent (hn : 0 < n) : m ≤ n := Nat.le_of_dvd hn w.multiple

theorem half (hn : 0 < n) :
    M.radius * (ρ/2) ≤ (M.radius * (r₀))/2 := by
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
      (Nat.cast_pos.mpr w.pos) (by exact_mod_cast w.parent hn)) M.radius_pos.le) two_pos.le

theorem exterior (hn : 0 < n) (hO : near M n t O) (hf : Far M n x t) :
    Unroll.Remote M n x.center O := by
  refine remote ?_ hO hf
  linarith only [w.half hn,w.room]

private theorem fine {d : ℕ} {s : Finset (Cell d)}
    (hn : 0 < n) (hd : 0 < d) (h₀ : m ∣ d) (hg : near M n s g) :
    M.Valid (Cell.center (n := m)) (r₀) univ g := by
  obtain ⟨l,rfl⟩ := h₀
  have hl := Nat.pos_of_mul_pos_left hd
  refine Model.recenter hg fun i _ => ⟨Cell.parent hl i,mem_univ _,?_⟩
  have hu : 4 * (1/(m:ℝ)) ≤ M.radius * (r₀) :=
    mul_le_mul_of_nonneg_right w.wide (by positivity)
  have hp := Cell.parent_dist hl i
  rw [show 2/(m:ℝ) = 2*(r₀) by ring] at hp
  linarith only [w.half hn,hp,hu]

theorem cover (hn : 0 < n) {q : Finset (Cell (n*b))}
    (hg : M.Valid Cell.center σ q g) :
    M.Valid (Cell.center (n := m)) (r₀) univ g :=
  w.fine hn (Nat.mul_pos hn (lt_of_lt_of_le (by decide : 0 < 4) w.scale))
    (dvd_mul_of_dvd_left w.multiple b) (tighter hn w.scale hg)

theorem union (hn : 0 < n) (hg : near M n {x} g) (hO : near M n t O)
    (hf : Far M n x t) :
    M.Valid (Cell.center (n := m)) (r₀) univ (Patch.union g O) :=
  w.fine hn (Nat.mul_pos hn (lt_of_lt_of_le (by decide : 0 < 4) w.scale))
    (dvd_mul_of_dvd_left w.multiple b) (paired hg hO hf)

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading
end
