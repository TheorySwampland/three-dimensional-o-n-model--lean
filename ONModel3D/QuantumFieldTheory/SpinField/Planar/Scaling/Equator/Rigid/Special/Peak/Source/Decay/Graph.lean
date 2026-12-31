module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Measure

/-! The cost of a single edge is uniform on the entire chart.
The constant part uses finiteness of the law and the singular
part uses domination by ordinary volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay

open Filter MeasureTheory Real Set Cloud
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

def edgeCost (β : ℝ) := law univ + ∫⁻ y, ENNReal.ofReal (inner β y)

variable {β : ℝ} {n : ℕ}

theorem finite (hb : β < 3/4) : edgeCost β ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
    ne_of_lt ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt (inner_integrable hb).2)⟩

theorem edge (hb : 0 ≤ β) (x : Point 2) :
    (∫⁻ y, (fee β x y)^2 ∂law) ≤ edgeCost β := by
  refine (lintegral_mono (g := fun y => 1 + ENNReal.ofReal (inner β (y-x))) fun y => ?_).trans ?_
  · rw [fee,← pow_mul,← ENNReal.ofReal_pow (zero_le_one.trans (weight_one _ _ _))]
    exact (ENNReal.ofReal_le_ofReal (fourth hb _ _)).trans
      (ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_one]))
  rw [lintegral_add_left measurable_const,lintegral_const,one_mul,edgeCost]
  exact add_le_add le_rfl ((lintegral_mono' law_le le_rfl).trans_eq
    (lintegral_sub_right_eq_self (fun y => ENNReal.ofReal (inner β y)) x))

def graph (hb : 0 ≤ β) : Prices law (edgeCost β) where
  one := fee β 0
  pair := fee β
  one_ge := fee_ge β 0
  pair_ge := fee_ge β
  symmetric x y := by rw [fee,fee,weight_comm β x y]
  measurable_one := fee_left β 0
  measurable_pair := fee_measurable β
  square_one := edge hb 0
  square_pair := edge hb

theorem ticket (hb : 0 ≤ β) (x : Config 2 n) (i : Fin n) :
    ENNReal.ofReal (near x i ^ (-β)) ^ 2 ≤ ∑ j, (graph hb).ticket x i j := by
  have he (j : Fin n) := Finset.single_le_sum
    (f := (graph hb).ticket x i) (fun _ _ => bot_le) (Finset.mem_univ j)
  rcases near_charge β 0 0 x i with h|h|⟨j,hj,h⟩
  · refine (pow_le_pow_left' (ENNReal.ofReal_le_ofReal h) 2).trans ?_
    simpa only [Prices.ticket,ite_eq_left rfl] using! he i
  · refine (pow_le_pow_left' (ENNReal.ofReal_le_ofReal h) 2).trans ?_
    simpa only [Prices.ticket,ite_eq_left rfl] using! he i
  have h₂ := he j
  rw [Prices.ticket,ite_eq_right hj,(graph hb).symmetric] at h₂
  exact (pow_le_pow_left' (ENNReal.ofReal_le_ofReal h) 2).trans h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay
end
