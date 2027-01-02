module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Movement

/-! Spend one positive gap from the price of passive letters to the actual derivative. The region of the resulting channel can be empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Space Fiber Carrier unit)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X V Y W : Finset Site}
    {a χ : Wide} {l : List ↥V} {i j : ↥V}
    (p : ∀ i : ↥V, Fiber F v r {i.val})
open Precision.Seed (Bare)
open Acceleration.Start (Channel damp damp_loss measurable_damp factor factor_one price_damp)
open Slot (price price_pos)
variable {η θ : Wide} {B : ℝ} (D : Bare F u r X η θ B)
    (ha : η.val ≤ a.val) (ha' : a.val ≤ θ.val) (hχ : a.val < χ.val)
set_option maxHeartbeats 900000

def reserve (X : Finset Site) (a χ : Wide) :=
  (χ.val - a.val) * ((X.card+1 : ℕ) : ℝ)

theorem reserve_pos (hχ : a.val < χ.val) (X : Finset Site) :
    0 < reserve X a χ :=
  mul_pos (sub_pos.mpr hχ) (Nat.cast_pos.mpr (Nat.succ_pos _))

def responseChannel (j : ℕ) :
    Channel (Fiber F u r X) (Site × Fiber F u r X)
      (((X.card+1 : ℕ) : ℝ) * factor B (reserve X a χ)^(j+1)) where
  run w := damp F (χ.val-a.val) w.val • D.run a j w
  test f := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    exact ((measurable_damp _ _).comp measurable_subtypeVal).mul (D.test a j f)
  nonneg := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg
    (zero_le_one.trans (factor_one D.one (reserve_pos hχ X))) _)
  cost w := by
    have hp : 0 ≤ damp F (χ.val-a.val) w.val := (Real.exp_pos _).le
    rw [norm_smul_of_nonneg hp]
    refine (mul_le_mul_of_nonneg_left (D.cost _ ha ha' j w) hp).trans ?_
    have h := damp_loss D.one (reserve_pos hχ X) (Nat.succ_pos X.card) (Nat.le_succ X.card)
      F w.val j
    have he : reserve X a χ / ((X.card+1 : ℕ) : ℝ) = χ.val-a.val :=
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    rwa [he] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
