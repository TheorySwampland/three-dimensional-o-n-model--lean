module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Move
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A graph on a connected support may be sent to the entire parent
image or, for a short support, to a single parent. Its native charts
remain unchanged even in the second case. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {L D A p B s H r σ : ℝ}


open Atlas Pressure.Geometry

variable {hb : 0 < b} {t : Finset (Cell (n*b))} {y : Finset (Cell n)} {hh : 0 ≤ H}

def Route (hb : 0 < b) (t : Finset (Cell (n*b))) (y : Finset (Cell n)) : Prop :=
  y = t.image (Cell.parent hb) ∨ ∃ i ∈ t, 8*t.card ≤ b ∧ y = {Cell.parent hb i}

theorem Route.inside (h : Route hb t y) : y ⊆ t.image (Cell.parent hb) := by
  rcases h with rfl|⟨i,hi,_,rfl⟩
  · exact Subset.rfl
  exact singleton_subset_iff.mpr (mem_image_of_mem _ hi)

theorem Route.near (h : Route hb t y) (hn : 0 < n)
    (ht : (contact (n*b) H hh).Connected t) (hH : 16 ≤ H) :
    ∀ i ∈ t, ∃ j ∈ y, dist i.center j.center ≤ H/(4*n) := by
  intro i hi
  rcases h with rfl|⟨j,hj,hs,rfl⟩
  · refine ⟨_,mem_image_of_mem _ hi,(Cell.parent_dist hb i).trans ?_⟩
    field_simp
    linarith
  exact ⟨_,mem_singleton_self _,distance hn hb hH ht hs hj hi⟩

namespace Model

variable {M : Model F}

theorem room (hn : 0 < n) (hb' : 4 ≤ b) (hH : H ≤ 3*M.radius) :
    H/(4*n) + M.radius * (1/((n*b:ℕ):ℝ)) ≤ M.radius * (1/(n:ℝ)) := by
  have hb : (4:ℝ) ≤ b := by exact_mod_cast hb'
  have hp : 0 < (b:ℝ) := by linarith
  rw [Nat.cast_mul]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hH hp.le,
    mul_le_mul_of_nonneg_left hb M.radius_pos.le]

variable (h : Route hb t y) (hn : 0 < n) (hb' : 4 ≤ b)
    (ht : (contact (n*b) H hh).Connected t) (hH : 16 ≤ H) (hL : H ≤ 3*M.radius)

include h hn hb' ht hH hL in
theorem fit (x : M.Label Cell.center (1/((n*b:ℕ):ℝ)) t) :
    M.Valid Cell.center (1/(n:ℝ)) y x.val := by
  refine recenter x.property fun i hi => ?_
  obtain ⟨j,hj,hij⟩ := h.near hn ht hH i hi
  exact ⟨_,hj,(add_le_add hij le_rfl).trans (room hn hb' hL)⟩

include hn hb ht in
theorem charge (x : M.Label Cell.center (1/((n*b:ℕ):ℝ)) t) :
    M.price (1/(n:ℝ)) x.val ≤
      ((b:ℝ)^M.exponent * exp (M.toll H*t.card)) * M.price (1/((n*b:ℕ):ℝ)) x.val := by
  have he : (1:ℝ)/n / (1/((n*b:ℕ):ℝ)) = b := by rw [Nat.cast_mul]; field_simp
  have hr : (1:ℝ)/((n*b:ℕ):ℝ) ≤ 1/n :=
    one_div_le_one_div_of_le (by positivity)
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_right n hb))
  rw [← he]
  exact M.reprice ht Cell.center_norm (fun _ _ hu => by rw [← div_eq_mul_one_div]; exact hu)
    hh (by positivity) hr x

end Model


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
