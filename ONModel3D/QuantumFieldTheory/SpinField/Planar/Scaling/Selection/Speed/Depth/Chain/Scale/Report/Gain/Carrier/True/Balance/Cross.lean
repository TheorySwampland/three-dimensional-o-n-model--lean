module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Source
import Mathlib.Tactic.Ring

/-! A rectangular mixed difference compares two reading orders. One
marginal gives the first exchange and the other gives the second. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset
open scoped Classical

namespace Schedule

variable (μ ρ : Schedule) {V : Finset Site} {u v : Site}

def cross (μ ρ : Schedule) (V : Finset Site) (u v : Site) (H : Finset Site → ℝ) :=
  μ.mean V u fun S => ρ.mean V v fun T =>
    (H (S ∪ T) - H (insert u (S ∪ T))) -
      (H (insert v (S ∪ T)) - H (insert u (insert v (S ∪ T))))

theorem commute (hu : u ∈ V) (hv : v ∈ V) (f : Finset Site → Finset Site → ℝ) :
    μ.mean V u (fun S => ρ.mean V v (f S)) =
      ρ.mean V v (fun T => μ.mean V u fun S => f S T) := by
  simp only [μ.expand hu,ρ.expand hv,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem cross_comm (hu : u ∈ V) (hv : v ∈ V) (H : Finset Site → ℝ) :
    μ.cross ρ V u v H = ρ.cross μ V v u H := by
  unfold cross
  rw [μ.commute ρ hu hv]
  refine ρ.congr hv fun T _ _ => μ.congr hu fun S _ _ => ?_
  rw [union_comm S T,insert_comm u v]
  ring

theorem row (hu : u ∈ V) (H : Finset Site → ℝ) :
    ∑ v ∈ V, μ.cross ρ V u v H = μ.change V u H := by
  unfold cross change
  rw [← μ.sum]
  refine μ.congr hu fun S hS _ => ?_
  have he := ρ.telescope V fun T => H (S ∪ T) - H (insert u (S ∪ T))
  have hU (v : Site) (T : Finset Site) : S ∪ insert v T = insert v (S ∪ T) := by
    ext i
    simp
  simpa only [hU,union_empty,union_eq_right.mpr hS,insert_eq_of_mem hu,sub_self,sub_zero] using he

theorem column (hv : v ∈ V) (H : Finset Site → ℝ) :
    ∑ u ∈ V, μ.cross ρ V u v H = ρ.change V v H := by
  rw [← ρ.row μ hv H]
  exact sum_congr rfl fun _ hu => μ.cross_comm ρ hu hv H

theorem reorder (hv : v ∈ V) (H : Finset Site → ℝ) :
    μ.change V v H - ρ.change V v H =
      ∑ u ∈ V, (μ.cross ρ V v u H - μ.cross ρ V u v H) := by
  rw [sum_sub_distrib,μ.row ρ hv,μ.column ρ hv]

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
