module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Count.Site
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum a uniform size estimate over every support at the fixed
root. The price of selecting the root object is independent of
the largest size present in the finite domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Count

open Finset
open scoped Classical

variable {H u D : ℝ} {x : Site} {S : Finset (Finset Site)} {w : Finset Site → ℝ}

private theorem group (hs : ∀ V ∈ S, x ∈ V ∧ Connected H V)
    (hD : 0 ≤ D) (hu : 0 ≤ u) (ht : constant H * u ≤ 1/2)
    (hw : ∀ V ∈ S, w V ≤ D * u^(V.card-1)) (n : ℕ) :
    ∑ V ∈ S with V.card-1 = n, w V ≤ constant H*D*(1/2)^n := by
  let T := S.filter fun V => V.card-1 = n
  have h (V) (hv : V ∈ T) : x ∈ V ∧ Connected H V ∧ V.card = n+1 := by
    obtain ⟨hs',he⟩ := mem_filter.mp hv
    obtain ⟨hx,hc⟩ := hs V hs'
    have := card_pos.mpr hc.1
    exact ⟨hx,hc,by omega⟩
  have hp := zero_le_one.trans (one_le_constant H)
  calc
    _ ≤ ∑ _ ∈ T, D*u^n := sum_le_sum fun V hV =>
      (hw V (mem_filter.mp hV).1).trans_eq (by rw [(mem_filter.mp hV).2])
    _ = T.card*(D*u^n) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ constant H^(n+1)*(D*u^n) :=
      mul_le_mul_of_nonneg_right (site h) (by positivity)
    _ = constant H*D*(constant H*u)^n := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hp hu) ht _) (mul_nonneg hp hD)

theorem sum_root (hs : ∀ V ∈ S, x ∈ V ∧ Connected H V)
    (hD : 0 ≤ D) (hu : 0 ≤ u) (ht : constant H * u ≤ 1/2)
    (hw : ∀ V ∈ S, w V ≤ D * u^(V.card-1)) :
    ∑ V ∈ S, w V ≤ constant H*D*2 := by
  let N := S.sup card + 1
  have hm : ∀ V ∈ S, V.card - 1 ∈ range N :=
    fun V hV => mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.sub_le V.card 1).trans (le_sup (f := card) hV)))
  rw [← sum_fiberwise_of_maps_to (g := fun V : Finset Site => V.card-1) hm]
  refine (sum_le_sum (fun n _ => group hs hD hu ht hw n)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_geometric_two_le N)
    (mul_nonneg (zero_le_one.trans (one_le_constant H)) hD)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Count
end
