module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Single

/-! Price the product with one uncompressed root and all other
children compressed. The distinguished index occurs exactly once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Finset Network Network.Flow
open Network.Flow.Slot (Mass)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid gap nearest chargeSet)
open Letter.Period.Magnetic.Report
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Activity (size)
open scoped Classical

variable {A Θ κ : Type} [Fintype A] [Fintype Θ] {m : ℕ}
    {Δ D M u σ α : ℝ} {F : Frame κ} (S : Step F u Δ σ m A Θ)

local notation "G" => Mass F u

def leg (s : Active m S.r) (j : Fin s.val.card → Mode A)
    (k : Fin s.val.card) (U : A → G) : ℝ :=
  ‖S.combined S.op.base U (S.depth s j k) (j k)‖ *
    (tile F m (S.depth s j k)).val^(-Placement.loss F S.η.val)

theorem leg_nonneg (s : Active m S.r) (j : Fin s.val.card → Mode A)
    (k : Fin s.val.card) (U : A → G) : 0 ≤ leg S s j k U :=
  mul_nonneg (norm_nonneg _) (Real.rpow_pos_of_pos (tile F _ _).property _).le

def price (D M α : ℝ) :=
  max (S.C * max 1 ‖S.mark‖) (2*S.cost D M α)

theorem price_pos (D M α : ℝ) : 0 < price S D M α :=
  lt_max_of_lt_left (mul_pos S.positive (lt_max_of_lt_left zero_lt_one))

variable {S}

theorem charge_mono {a b : ℝ} (hab : a ≤ b) (α : ℝ) (s : Finset (Grid m)) (i : Grid m) :
    charge a α s i ≤ charge b α s i :=
  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hab (by positivity))
    (Real.rpow_pos_of_pos (nearest_pos s i) _).le

theorem product_price (h : S.Estimate D α) (hM : 0 < M) (hΔ : Δ ≤ 3)
    (θ : Θ) (s : Active m S.r) (j : Fin s.val.card → Mode A) (k : Fin s.val.card)
    (U v : A → G) (hu : ‖(S.scalar S.op.base U,U)‖ ≤ M) :
    (∏ l, ‖S.weights.z θ (site s.val l) (j l)‖) *
      (‖input S.mark (j k) v‖ * ∏ l ∈ univ.erase k, leg S s j l U) ≤
        ((width m:ℝ)^Δ * size v) * chargeSet (price S D M α) α s.val := by
  let w (l : Fin s.val.card) := ‖S.weights.z θ (site s.val l) (j l)‖
  let g (l : Fin s.val.card) := charge (price S D M α) α s.val (site s.val l)
  have hg : chargeSet (price S D M α) α s.val = ∏ l, g l :=
    (prod_site s.val (charge _ _ s.val)).symm
  have hr : w k * ‖input S.mark (j k) v‖ ≤ ((width m:ℝ)^Δ * size v) * g k := by
    have hs : 0 ≤ size v := sum_nonneg fun _ _ => norm_nonneg _
    have := mesh_pos m
    exact (root_price S.weights S.mark S.positive hΔ h.nonneg s.val (site s.val k)
      θ (j k) v).trans (mul_le_mul_of_nonneg_left (charge_mono (le_max_left _ _) _ _ _)
        (by positivity))
  have hl (l : Fin s.val.card) : w l * leg S s j l U ≤ g l :=
    (other_price h hM θ s.val (site s.val l) (j l) U hu).trans
      (charge_mono (le_max_right _ _) _ _ _)
  have hw (l) := mul_nonneg (show 0 ≤ w l from norm_nonneg _) (leg_nonneg S s j l U)
  rw [hg,← mul_prod_erase univ w (mem_univ k),← mul_prod_erase univ g (mem_univ k),
    mul_mul_mul_comm,← prod_mul_distrib,← mul_assoc ((width m:ℝ)^Δ * size v) (g k)]
  exact mul_le_mul hr (prod_le_prod₀ (fun l _ => hw l) (fun l _ => hl l))
    (prod_nonneg fun l _ => hw l) ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
end
