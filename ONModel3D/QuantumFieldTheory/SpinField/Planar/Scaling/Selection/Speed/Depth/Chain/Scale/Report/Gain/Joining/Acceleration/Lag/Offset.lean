module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Calibration
import Mathlib.Tactic.Positivity

/-! Normalize the retained graph by the full low dilation.
The price of the missing steps is a constant fixed with the
collar, before choosing the depth of the main block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag

open Filter
open scoped Topology


open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Network.Flow.Slot (price price_pos scale shrinkBy Mass Local Room Placement)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (place measurable_place local_place place_price
  shift translate marks_shift)
open Calibration.High (Panel)
variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {p : Placement F u}
    {h : Room F u η γ} {a n : ℕ}

open Letter.Period.Magnetic.Packing (Grid)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {U H : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {δ C b D d P : ℝ} {l k : ℕ}
    {m : Panel h p H U} {L L₀ L₁ : U ≃L[ℝ] U}

local notation "E" => Mass F u

def price (m : Panel h p H U) (a : ℕ) (L₀ : U ≃L[ℝ] U) :=
  priceFactor F η a * ((1+‖packet m‖)*‖L₀.symm.toContinuousLinearMap‖)

omit [CompleteSpace H] in
theorem backward (h₀ : ∀ x, m.i (L₀ x) = (m.t^a) (m.i x))
    (h₁ : ∀ x, m.i (L₁ x) = (m.t^n) (m.i x))
    (hL : ∀ x, m.i (L x) = (m.t^(a+n)) (m.i x)) (x : U) :
    L₁ (L.symm x) = L₀.symm x := by
  apply L₀.injective
  apply m.injective
  rw [L₀.apply_symm_apply,h₀,h₁]
  have hu := hL (L.symm x)
  rw [pow_add,mul_apply_eq_comp,L.apply_symm_apply] at hu
  exact hu.symm

namespace Collar
variable (w : Collar F u r δ a)

def image (m : Panel h p H U) (n : ℕ) (L : U ≃L[ℝ] U) (i : Grid l) :=
  (w.move h i).comp ((m.lift n).comp (m.S.comp L.symm.toContinuousLinearMap))

omit [CompleteSpace H] in
theorem image_apply (i : Grid l) (x : U) :
    w.image m n L i (L x) = w.move h i (m.lift n (m.S x)) := by
  change w.move h i (m.lift n (m.S (L.symm (L x)))) = _
  rw [L.symm_apply_apply]

theorem image_bound (h₀ : ∀ x, m.i (L₀ x) = (m.t^a) (m.i x))
    (h₁ : ∀ x, m.i (L₁ x) = (m.t^n) (m.i x))
    (hL : ∀ x, m.i (L x) = (m.t^(a+n)) (m.i x))
    (hc : ∀ x, ‖L₁.symm x‖ ≤ C*(m.α*(m.a*γ))^n*‖x‖)
    (he : error m C n ≤ 1) (i : Grid l) :
    ‖w.image m n L i‖ ≤ price m a L₀ := by
  have hp := priceFactor_pos F η a
  refine ContinuousLinearMap.opNorm_le_bound _ (by unfold price; positivity) fun x => ?_
  change ‖w.move h i (m.lift n (m.S (L.symm x)))‖ ≤ _
  rw [restored_exact m h₁,backward h₀ h₁ hL,price,mul_assoc,mul_assoc]
  refine ((w.move h i).le_of_opNorm_le ((w.cut i).norm_push h) _).trans
    (mul_le_mul_of_nonneg_left ?_ hp.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (L₀.symm.toContinuousLinearMap.le_opNorm x)
    (by positivity : 0 ≤ 1+‖packet m‖))
  rw [add_mul,one_mul]
  have hu := (restored_offset m hc (L₀.symm x)).trans
    (mul_le_of_le_one_left (norm_nonneg _) he)
  exact (norm_le_norm_sub_add _ (packet m (L₀.symm x))).trans
    (add_le_add hu ((packet m).le_opNorm _))

end Collar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag
end
