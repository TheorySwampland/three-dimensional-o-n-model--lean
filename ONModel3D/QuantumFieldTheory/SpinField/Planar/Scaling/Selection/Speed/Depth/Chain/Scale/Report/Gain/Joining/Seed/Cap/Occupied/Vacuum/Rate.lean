module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum.Board
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local.Root
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Sum the per-cell graph estimates in the pressure norm at the actual fee. The resulting bound is uniform in the mesh size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum

open Finset Network.Flow
open Spherical
open Spherical.Atlas (Cell)
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Coupling (compatible)
open Spherical.Mixed (Graph)
open Spherical.Pressure
open Spherical.Pressure.Geometry (active)
open Spherical.Pressure.Convolution (Carried lift)
open Spherical.Pressure.Grid.Actual (enter enter_mem enter_read enter_bound)
open Letter.Period.Magnetic (N)
open Slot (Mass)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F} {u r : ℝ}
    {n : ℕ} {A : ℝ}
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {i : Finset (Cell n)}
    (S : U →L[ℝ] Mass F' u) (P : Finset (Cell n) → N Graph →L[ℝ] U)
    (ha : 0 ≤ A) (b : ℕ) (p : ℝ) (k : ℕ)
    (f : Finset (Cell n) → N Graph)

local notation "W" => Spherical.Projection.Carrier.Common (Mass F' u)
local notation "fee₀" => Spherical.Projection.Price.weight b p (4*k)
local notation "G₀" => Grid.Record.coordinate
local notation "θ" => (1/(n:ℝ))

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

open Real
variable {ξ D C q : ℝ}

def rate (k : ℕ) (q : ℝ) := exp (4*k:ℝ) * q
def limit (b k : ℕ) (p D C ξ q : ℝ) :=
  D * (b:ℝ)^p * C * (rate k q / ξ)

theorem rate_power (hξ : 0 < ξ) (hq : 0 ≤ q) (h : rate k q ≤ ξ)
    {m : ℕ} (hm : 0 < m) :
    rate k q ^ m ≤ ξ ^ m * (rate k q / ξ) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hv : 0 ≤ rate k q := mul_nonneg (exp_pos _).le hq
  rw [pow_succ,pow_succ,mul_assoc, mul_div_cancel₀ _ hξ.ne']
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv h t) hv

theorem limit_pos (hξ : 0 < ξ) (hD : 0 ≤ D) (hC : 0 ≤ C) (hq : 0 ≤ q) :
    0 ≤ limit b k p D C ξ q := by
  unfold limit rate
  positivity

theorem rate_fee (hξ : 0 < ξ) (hD : 0 ≤ D) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hb : 1 ≤ b) (hp : 0 ≤ p) (h : rate k q ≤ ξ) {m : ℕ} (hm : 0 < m) :
    D * ((fee₀) m * (C * q ^ m)) ≤ ξ ^ m * limit b k p D C ξ q := by
  rw [Spherical.Projection.Price.weight,mul_comm (4*(k:ℝ)),Real.exp_natCast_mul]
  calc
    _ = D * Spherical.Projection.Price.extra b p m * C * rate k q ^ m := by
      rw [rate,mul_pow]
      ring
    _ ≤ D * (b:ℝ)^p * C * (ξ ^ m * (rate k q / ξ)) := by
      have hw : 0 ≤ rate k q := mul_nonneg (exp_pos _).le hq
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Spherical.Projection.Price.upper (by exact_mod_cast hb) hp m) hD) hC)
        (rate_power k hξ hq h hm) (pow_nonneg hw _) (by positivity)
    _ = _ := by unfold limit; ring

theorem entry_bound (hn : 0 < n) (hξ : Grid.Local.Summation ha ξ)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hb : 1 ≤ b) (hp : 0 ≤ p) (h : rate k q ≤ ξ)
    (hP : ∀ j, 1 + ‖S‖ * ‖P j‖ ≤ D) (hf : ∀ j, ‖f j‖ ≤ C * q ^ j.card) :
    ‖entry S P ha b p k f‖ ≤ limit b k p D C ξ q := by
  have hc := limit_pos b p k hξ.1 hD hC hq
  have hx (j) (hj : j ∈ active n A ha) :
      ‖G₀ j (entry S P ha b p k f)‖ ≤ ξ^j.card * limit b k p D C ξ q := by
    have h₀ : 0 ≤ (fee₀) j.card := (Spherical.Projection.Carrier.positive
      (by exact_mod_cast hb : 1 ≤ (b:ℝ)) p k j.card).le
    refine (coordinate_bound S P ha b p k f hj).trans ?_
    exact (mul_le_mul (hP j) (mul_le_mul_of_nonneg_left (hf j) h₀)
      (mul_nonneg h₀ (norm_nonneg _)) hD).trans
        (rate_fee b p k hξ.1 hD hC hq hb hp h (card_pos.mpr (Geometry.active_connected j hj).1))
  refine ((Grid.canvas n ha).family ℝ (fun _ => W)).bound _ _ hc fun x => ?_
  let _ : DecidableEq (Cell n) := fun _ _ => Classical.propDecidable _
  refine (sum_le_sum fun j hj => hx j (mem_filter.mp hj).1).trans ?_
  rw [← sum_mul]
  refine mul_le_of_le_one_left hc (le_trans (le_of_eq ?_) (hξ.2 _ hn x))
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum
end
