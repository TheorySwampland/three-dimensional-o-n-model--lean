module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Push
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The total cost of the protected legs is controlled by a
product of nearest-neighbor powers. Keep one spare exponent for
the analytic variation of the magnetic dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial

open MeasureTheory Finset Network Network.Flow Real
open Network.Flow.Slot (price size)
open QFTInfra.Foundation (Point)
open Packing (Points distance)
open Volume (unitVolume unitVolume_pos omega balls)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u q Δ σ : ℝ} {k : ℕ}

theorem gap_bound (x : Points k) (s : Fin k → ℝ) (hs : ∀ i, 0 < s i)
    (hl : ∀ i, s i ≤ 1) :
    omega x s 2 ≤ unitVolume * ((k:ℝ)*log 2 + ∑ i, -log (s i)) := by
  let z := fun i (_ : Unit) => x i
  let t := fun i (_ : Unit) => s i
  have hi (i) := Volume.integrable (z i) (t i) 2 (fun _ => hs i)
  calc
    _ ≤ ∑ i, omega (z i) (t i) 2 := by
      unfold omega
      rw [← integral_finsetSum _ (fun i _ => hi i)]
      refine setIntegral_mono_on (Volume.integrable x s 2 hs)
        (integrable_finsetSum _ (fun i _ => hi i)) measurableSet_Ioc fun y _ => ?_
      have he : balls x s y = ⋃ i, balls (z i) (t i) y := by
        ext a
        simp only [balls,Set.mem_iUnion,Set.mem_ofPred_eq,z,t,exists_const]
      simp only [Volume.density,Volume.mass,he,← sum_div]
      exact div_le_div_of_nonneg_right (measureReal_iUnion_fintype_le _) (by positivity)
    _ = _ := by
      have he (i) : omega (z i) (t i) 2 = unitVolume * (log 2 + -log (s i)) := by
        rw [omega_single (x i) (hs i) ((hl i).trans one_le_two),
          log_div (by norm_num) (hs i).ne',sub_eq_add_neg]
      simp only [he,← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

namespace Layout

variable (g : Layout F u q) (η : Wide) {x : Points k}

def depth (x : Points k) := ∑ i, -log (g.unitAt x i).val

theorem measurable_depth (k : ℕ) : Measurable (g.depth (k := k)) :=
  Finset.measurable_sum _ fun i _ =>
    (measurable_subtypeVal.comp (g.measurable_unitAt i)).log.neg

theorem depth_nonneg (hx : Good q x) : 0 ≤ g.depth x :=
  sum_nonneg fun i _ => neg_nonneg.mpr (log_nonpos (g.unitAt x i).property.le (g.le_one hx i))

theorem price_eq (c : Fin k → Fin 2) :
    price F η.val (g.family c x) = F.cost^k * exp (η.val * (1 + (k:ℝ) +
      gapRate F.ratio.val * omega x (fun i => (g.unitAt x i).val) 2)) := by
  have hc : count (g.family c x).2 = 0 := sum_eq_zero fun _ _ => rfl
  rw [price,size,hc,pow_zero,mul_one,Nat.cast_zero,add_zero]
  rfl

theorem gap_cost (hs : Placement.loss F η.val ≤ σ) (hx : Good q x) :
    η.val * (gapRate F.ratio.val * omega x (fun i => (g.unitAt x i).val) 2) ≤
      σ * ((k:ℝ)*log 2 + g.depth x) := by
  have hh := gap_bound x (fun i => (g.unitAt x i).val)
    (fun i => (g.unitAt x i).property) (g.le_one hx)
  have he := η.nonneg
  have hg := gapRate_pos F.ratio.val
  have hσ : η.val * gapRate F.ratio.val * unitVolume ≤ σ := by
    unfold Placement.loss at hs
    linarith only [hs,mul_nonneg (mul_nonneg he hg.le) unitVolume_pos.le]
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hh (mul_nonneg he hg.le)).trans
    ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hσ
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg one_le_two)) (g.depth_nonneg hx))))

def priceBase (α σ : ℝ) :=
  F.cost * exp (η.val + σ*log 2) * (g.fraction / F.period)^(-α)

theorem priceBase_pos (α σ : ℝ) : 0 < g.priceBase η α σ :=
  mul_pos (mul_pos F.cost_pos (exp_pos _))
    (rpow_pos_of_pos (div_pos g.pos F.period_pos) _)

theorem power_price {α : ℝ} (ha : 0 ≤ α) (hx : Good q x) :
    exp (α*g.depth x) ≤
      ((g.fraction / F.period)^(-α))^k * ∏ i, distance x i ^ (-α) := by
  unfold depth
  rw [mul_sum,Real.exp_sum]
  have hh (i) : exp (α * -log (g.unitAt x i).val) ≤
      (g.fraction / F.period)^(-α) * distance x i ^ (-α) := by
    rw [show α * -log (g.unitAt x i).val = log (g.unitAt x i).val * (-α) by ring,
      ← Real.rpow_def_of_pos (g.unitAt x i).property,
      ← Real.mul_rpow (div_pos g.pos F.period_pos).le (hx i).2.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos (div_pos g.pos F.period_pos) (hx i).2)
      (g.bounds hx i).1 (neg_nonpos.mpr ha)
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod₀ (s := univ) (fun i _ => (exp_pos _).le) (fun i _ => hh i)

theorem priced (hs : Placement.loss F η.val ≤ σ) (ha : 0 ≤ Δ+2*σ)
    (c : Fin k → Fin 2) (hx : Good q x) :
    price F η.val (g.diagram c x).val * exp ((Δ+σ)*g.depth x) ≤
      exp η.val * g.priceBase η (Δ+2*σ) σ ^ k * ∏ i, distance x i ^ (-(Δ+2*σ)) := by
  rw [g.diagram_val c hx,g.price_eq, mul_assoc,← exp_add]
  have h := g.gap_cost η hs hx
  have ht := F.cost_pos
  refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (show _ ≤ η.val + (k:ℝ)*(η.val+σ*log 2)+(Δ+2*σ)*g.depth x by linarith only [h]))
      (pow_nonneg ht.le k)) ?_
  rw [exp_add,exp_add,exp_natCast_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (g.power_price ha hx) (by positivity)) (by positivity)).trans_eq ?_
  rw [priceBase,mul_pow,mul_pow]
  ring

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial
end
