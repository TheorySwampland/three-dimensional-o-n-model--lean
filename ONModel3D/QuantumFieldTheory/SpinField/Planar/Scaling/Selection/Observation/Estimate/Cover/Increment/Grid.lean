module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Wall
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Signal

/-! The rounded support of every magnetic report, with a spare
lattice edge, fits in the prediction cube. Its translates preserve
the required separation, also in the presence of one fixed root. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Increment

open Critical Filter Stress.Fixed
open Stress.Fixed.Construction (reportScale)
open Construction.Mesh (Parameters)
open Equator.Peak.Wall (terminal)
open Common.Stokes (grid predictionRadius)

variable {α κ ξ σ : ℝ}

theorem eventually_grid (hp : Parameters α κ) (hξ : 0 < ξ)
    (hξ₁ : ξ < 1) (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ) :
    ∀ᶠ t in atTop,
      let n := terminal t
      let h := reportScale α κ n
      let r := ⌈8*((n:ℝ)*h)⌉₊+1
      let L := predictionRadius ξ σ t
      2 ≤ L ∧ r+1 ≤ L ∧ (r:ℝ) ≤ 10*((n:ℝ)*h) ∧
        ∀ {N : ℕ} v, v ∈ grid N n h → ∀ i, v i ∈ box r := by
  have he := Common.Stokes.ample hp le_rfl hξ hξ₁ hσ hδ (b := 1) le_rfl
  filter_upwards [he, Common.Stokes.scale hp le_rfl, Common.Stokes.radius_bounds hξ hξ₁ hσ]
    with t ht hs hl
  intro n h r L
  have hw : 4 ≤ (n:ℝ)*h := hs.length
  have ha : 9*((n:ℝ)*h) ≤ L :=
    (Common.Stokes.report_bounds hs).1.trans (Nat.cast_le.mpr (by simpa only [one_mul] using ht))
  have hr : (r:ℝ) < 8*((n:ℝ)*h)+2 := by
    rw [show r = ⌈8*((n:ℝ)*h)⌉₊+1 from rfl,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one (by linarith only [hw] : 0 ≤ 8*((n:ℝ)*h))]
  refine ⟨hl.1, ?_, by linarith only [hr,hw], ?_⟩
  · exact_mod_cast (show (r:ℝ)+1 ≤ L by linarith only [hr,hw,ha])
  intro N v hv i
  exact Cut.box_subset (Nat.le_succ _) (Fintype.mem_piFinset.mp hv i)

variable {L r m : ℕ} {x : Fin m → Site} {y : Site}

theorem grid_distance (hr : r ≤ L) (hx : ∀ i j, i ≠ j → 24*(L:ℝ) ≤ ‖x i-x j‖)
    {v : Fin m → Site} (hv : ∀ i, v i ∈ box r) (hL : 2 ≤ L) :
    Gap.Compact.ApartAt (x+v) (fun _ => L) := by
  have he (i) : ‖v i‖ ≤ L := (mem_box_norm.mp (hv i)).trans (Nat.cast_le.mpr hr)
  intro i j hij
  rw [dist_eq_norm, Pi.add_apply, Pi.add_apply]
  exact (le_of_eq (by ring)).trans_lt
    (Common.Stokes.shift_distance hL (he i) (he j) (hx i j hij))

theorem grid_distance_root (hr : r ≤ L) (hx : ∀ i j, i ≠ j → 24*(L:ℝ) ≤ ‖x i-x j‖)
    (hy : ∀ i, 24*(L:ℝ) ≤ ‖y-x i‖)
    {v : Fin m → Site} (hv : ∀ i, v i ∈ box r) (hL : 2 ≤ L) :
    Gap.Compact.ApartAt (Fin.cons y (x+v) : Fin (m+1) → Site) (fun _ => L) := by
  have he (i) : 10*((L:ℝ)+L) < dist y ((x+v) i) := by
    have hw : ‖v i‖ ≤ L := (mem_box_norm.mp (hv i)).trans (Nat.cast_le.mpr hr)
    have ht := Common.Stokes.shift_distance hL
      (by simp : ‖(0:Site)‖ ≤ (L:ℝ)) hw (hy i)
    rw [add_zero] at ht
    rw [dist_eq_norm, Pi.add_apply]
    linarith only [ht]
  intro i j hij
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (hij rfl).elim
  · exact he _
  · rw [dist_comm]
    exact he _
  exact grid_distance hr hx hv hL (fun h => hij (congrArg Fin.succ h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Increment
