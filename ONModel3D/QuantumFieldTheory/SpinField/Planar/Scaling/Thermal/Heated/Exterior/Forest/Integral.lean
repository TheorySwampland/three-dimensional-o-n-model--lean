module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Lift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Order

/-! Factorial estimates with a fixed number of magnetic insertions.
Only the integrated thermal labels contribute to the factorial. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest

open Filter MeasureTheory
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Thermal.Dose.Forest
open scoped Topology

variable {a C d : ℝ} {K : ℕ}

theorem coefficient_bound (M p : ℕ) (hK : 0 < K) (ha : 0 < a)
    (he : exponent a K < 3) (hC : 0 < C) (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ B > (0:ℝ), ∀ n R : ℕ, 0 < R → ∀ y : Fin p → LatticeBond, Spaced R d y →
      ∀ U : (Fin n → LatticeBond) → ℝ, Pinned M R K a C y U →
        ‖mass M R U / (n.factorial : ℝ)‖ ≤ Exclusion.majorant B (gain a K) n := by
  have hc := enlarged_pos a hC
  have hv := cost_pos (2*M+2) (exponent_pos ha K) he
  have hg := gain_pos ((exponent_le ha.le K).trans_lt he) hK
  have ht : 0 < (d^3)^p := by positivity
  obtain ⟨B,hB,h⟩ := Order.bound p (inv_pos.mpr ht)
    (mul_pos hc (mul_pos zero_lt_two hv)) hg
  refine ⟨B,hB,fun n R hR y hy U hu => ?_⟩
  obtain ⟨V,hV,hs⟩ := hu.lift hR ha.le hC hd hd' hy
  have hb := (hs (fun z => |z|) (fun _ => abs_nonneg _)).trans
    (hV.mass_bound hR hK hc ha he)
  simp only [Fintype.card_sum,Fintype.card_fin,Function.comp_def] at hb
  have hm : |mass M R U| ≤ mass M R (fun x => |U x|) := by
    rw [mass,mass,abs_div,abs_of_nonneg (by positivity : 0 ≤ ((R:ℝ)^3)^Fintype.card (Fin n))]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ n.factorial)]
  refine le_trans ?_ (h n)
  exact div_le_div_of_nonneg_right (hm.trans ((le_inv_mul_iff₀ ht).mpr hb)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest
