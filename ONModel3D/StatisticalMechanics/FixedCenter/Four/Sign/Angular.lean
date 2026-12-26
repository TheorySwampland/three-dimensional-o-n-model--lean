module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Circle
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Definition
import Mathlib.Tactic

/-! Restore the radii of the conditioned plane. The transverse pair is
bounded by the longitudinal pair through positivity of the equal charge
coefficient. The opposite-sign FKG comparison controls the mixed reading. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign

open LeeYang PhaseDiagram
open Large.Plane (magnet split radius bracket radius_nonneg radius_le_one bracket_eq_mean
  edgeCoupling siteField split_nonneg magnet_nonneg continuous_re_mul continuous_im bracket_add
  place place_first re_points)
open Moderate.Record (mean_nonneg)

variable {V E : Type} [Fintype V] [Fintype E] {N : ℕ+} {a b : Fin N} {J : E → ℝ}
  {g c : V → ℝ} (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (hg : ∀ i, 0 ≤ g i) (σ : V → Spin N)

def rotor (a b : Fin N) : Rotor V E :=
  ⟨u, v, edgeCoupling a b u v J σ, siteField a b g σ, Large.Plane.edgeCoupling_nonneg hJ σ,
    Large.Plane.siteField_nonneg hg σ⟩

local notation "S" => rotor u v hJ hg σ a b
local notation "r" => (fun i => radius a b (σ i))

theorem magnet_eq (i : V) : magnet a b u v J g σ i =
    r i * mean (S).action (fun η => (η i).val 0) := by
  rw [magnet, bracket_eq_mean]
  simp only [re_points]
  rfl

theorem pair_eq (i k : V) :
    split a b u v J g σ i k + Large.Plane.pair a b u v J g σ i k =
      r i * r k * mean (S).action (fun η => (η i).val 0 * (η k).val 0) := by
  have he : Continuous fun x : V → Circle => XY.im (x i) * XY.im (x k) :=
    (continuous_im i).mul (continuous_im k)
  rw [split, Large.Plane.pair, ← mul_add, ← bracket_add (continuous_re_mul i k) he,
    bracket_eq_mean]
  simp only [XY.real_mul, re_points, sub_add_cancel]
  rfl

theorem angular_triple_le (i j : V) :
    Large.Plane.triple a b u v J g σ i i j ≤
      r j * (r i * (mean (S).action (fun η => (η i).val 0) *
        mean (S).action (fun η => (η i).val 0 * (η j).val 0))) := by
  let B := mean (S).action (fun η => (η i).val 0) *
    mean (S).action (fun η => (η i).val 0 * (η j).val 0)
  have he := (Large.Plane.triple_le (a := a) (b := b) (u := u) (v := v) hJ hg σ i i j).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (split_nonneg (a := a) (b := b) (u := u) (v := v) hJ hg σ i j))
      (magnet_nonneg hJ hg σ i))
  rw [pair_eq u v hJ hg, magnet_eq u v hJ hg] at he
  have hu : Large.Plane.triple a b u v J g σ i i j ≤ r i * (r j * (r i * B)) :=
    he.trans_eq (by unfold B; ring)
  rcases (radius_nonneg (a := a) (b := b) (σ i)).eq_or_lt with hi | hi
  · dsimp only at hu ⊢
    rw [← hi, zero_mul] at hu
    rw [← hi, zero_mul, mul_zero]
    exact hu
  have hb := nonneg_of_mul_nonneg_right ((Large.Plane.triple_nonneg hJ hg σ i i j).trans hu) hi
  exact hu.trans (mul_le_of_le_one_left hb (radius_le_one _))

include hJ hg in
theorem angular_column (hab : a ≠ b) (hc : ∀ i, 0 ≤ c i) (j : V) {R K : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K) :
    ∑ i, c i * Large.Plane.triple a b u v J g σ i i j ≤
      price R K (magnet a b u v J g σ j)
        (bracket a b u v J g σ fun x => tail R (projection c a (place hab σ x))) := by
  let d (i : V) := c i * r i
  have hd (i) : 0 ≤ d i := mul_nonneg (hc i) (radius_nonneg _)
  have he : bracket a b u v J g σ (fun x => tail R (projection c a (place hab σ x))) =
      mean (S).action (fun η => tail R (projection d 0 η)) := by
    rw [bracket_eq_mean]
    simp only [projection, d, place_first, re_points, mul_assoc]
    rfl
  have hp : 0 ≤ mean (S).action (fun η => tail R (projection d 0 η)) :=
    mean_nonneg fun _ => tail_nonneg _ _
  rw [he, magnet_eq u v hJ hg]
  refine le_trans ?_ (scale_price hR hK hp (radius_le_one _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((S).column hd j hR hK) (radius_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_left (angular_triple_le u v hJ hg σ i j) (hc i)).trans_eq
    (by unfold d; ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign
