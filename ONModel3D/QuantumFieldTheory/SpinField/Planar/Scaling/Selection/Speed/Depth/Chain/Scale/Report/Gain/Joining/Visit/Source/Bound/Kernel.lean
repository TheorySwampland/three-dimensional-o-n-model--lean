module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Bound.Placed

/-! The compact kernel has one integrable majorant across the whole stationary neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short (units locations)
open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (Data Heights KernelBound)
open MvPowerSeries Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {u : Short.Free.Fields a α}
    {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : Wide}
    (y : Survey u o η)
    {σ : Type} [Fintype σ] {g : σ → (Fin r → ℝ) → ℝ}
    {I : Type*} {l : Filter I} {z : I → (Fin r → ℝ)} {P : I → FieldLaw 2}

open QFTInfra.Foundation (Point Config)
open MeasureTheory Finset
open Slot (shrinkBy)
open Letter.Period.Magnetic.Initial (Layout Good Admissible good)
open Letter.Period.Magnetic.Packing (Points)

variable {n : ℕ} {q R d : ℝ} {b : Spacing} {p : ℤ}
    (L : Initial.Layout F R q) (c : Fin n → Fin 2)

variable {ξ : Fin r → ℝ} {x : Config 2 n}

theorem dilated_bound (hb : b.val = F.period^p) (hb' : 1 ≤ b.val)
    (hx : Good q x) (hi : Function.Injective (b.val • x))
    (hd : 0 ≤ y.exponent ξ) (hd' : y.exponent ξ ≤ d)
    (hr : ∀ w : Family, Legal F.protect F.ratio.val w.2 → F.Tuned w → Plain w →
      Mark.datum o η y.x w ξ = y.standard w ξ) :
    |y.kernel ξ n c (b.val • x)| ≤
      max 1 ‖F.put o η.width (y.x ξ)‖ * L.majorant η c d x := by
  let a := fun i => b.val * (L.unitAt x i).val
  have ha (i) : 0 < a i := mul_pos b.property (L.unitAt x i).property
  have hle : (∏ i, a i^(-y.exponent ξ)) ≤ ∏ i, (L.unitAt x i).val^(-d) := by
    refine prod_le_prod₀ (fun i _ => (Real.rpow_pos_of_pos (ha i) _).le) fun i _ => ?_
    have ht := (L.unitAt x i).property
    exact (Real.rpow_le_rpow_of_nonpos ht (le_mul_of_one_le_left ht.le hb')
      (neg_nonpos.mpr hd)).trans (Real.rpow_le_rpow_of_exponent_ge ht
        (L.le_one hx i) (neg_le_neg hd'))
  have h := y.dilated_price L c hb hx hi hr
  have h₀ : 0 < ∏ i, a i^y.exponent ξ := prod_pos fun i _ => Real.rpow_pos_of_pos (ha i) _
  rw [abs_mul,abs_of_pos h₀] at h
  rw [L.majorant_eq η c hx]
  apply (mul_le_mul_iff_right₀ h₀).mp
  refine h.trans ?_
  have h₁ : 1 ≤ (∏ i, a i ^ y.exponent ξ) * ∏ i, (L.unitAt x i).val^(-d) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hle h₀.le)
    rw [← prod_mul_distrib]
    exact (prod_eq_one fun i _ => by
      rw [← Real.rpow_add (ha i),add_neg_cancel,Real.rpow_zero]).symm.le
  rw [← mul_assoc,← mul_assoc,mul_right_comm _ (max _ _)]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (zero_le_one.trans (le_max_left ..)) h₁) (Slot.price_pos _ _ _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
