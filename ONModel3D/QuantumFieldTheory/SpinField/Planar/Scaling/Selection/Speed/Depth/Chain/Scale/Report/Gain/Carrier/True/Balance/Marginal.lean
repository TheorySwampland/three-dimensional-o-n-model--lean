module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Moment
import Mathlib.Tactic.Positivity

/-! Expand a predecessor law on its finite support. A moment estimate
uniform over possible masks passes to the averaged exchange. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open scoped Classical

namespace Schedule

variable (μ : Schedule) {W V S : Finset Site} {v : Site}

theorem sum {I : Type} (t : Finset I) (f : I → Finset Site → ℝ) (V : Finset Site) (v : Site) :
    μ.mean V v (fun S => ∑ i ∈ t, f i S) = ∑ i ∈ t, μ.mean V v (f i) := by
  rw [← map_sum]
  exact congrArg (μ.mean V v) (funext fun S => (Finset.sum_apply _ _ _).symm)

theorem prob_nonneg (hv : v ∈ V) (S : Finset Site) : 0 ≤ μ.prob V v S :=
  μ.positive hv fun _ _ _ => by split <;> simp

theorem possible_support (hv : v ∈ V) (h : μ.Possible V v S) : S ⊆ V ∧ v ∉ S := by
  by_contra he
  have hz : μ.prob V v S = μ.mean V v (fun _ => 0) := by
    refine μ.congr hv fun T ht hn => ite_eq_right ?_
    exact fun he' => he (he' ▸ And.intro ht hn)
  rw [μ.const hv] at hz
  exact (ne_of_gt h) hz

theorem possible_part (hw : v ∈ W) (h : W ⊆ V) (hs : μ.Possible V v S) :
    μ.Possible W v (S ∩ W) := by
  unfold Possible prob
  rw [← μ.restrict hw h]
  refine lt_of_lt_of_le hs (μ.mono (h hw) ?_)
  intro T _ _
  by_cases he : T = S
  · subst T
    simp
  simp only [ite_eq_right he]
  split <;> simp

theorem expand (hv : v ∈ V) (f : Finset Site → ℝ) :
    μ.mean V v f = ∑ S ∈ (V.erase v).powerset, μ.prob V v S * f S := by
  let g (S T : Finset Site) := f S * (if T = S then 1 else 0)
  calc
    _ = μ.mean V v (fun T => ∑ S ∈ (V.erase v).powerset, g S T) := by
      refine μ.congr hv fun T hT hnot => ?_
      have ht : T ∈ (V.erase v).powerset := mem_powerset.mpr fun i hi =>
        mem_erase.mpr ⟨fun he => hnot (he ▸ hi),hT hi⟩
      simp [g,ht]
    _ = _ := by
      rw [μ.sum]
      refine sum_congr rfl fun S _ => ?_
      have he := map_smul (μ.mean V v) (f S) (fun T => if T = S then (1:ℝ) else 0)
      exact he.trans (mul_comm _ _)

theorem total (hv : v ∈ V) : ∑ S ∈ (V.erase v).powerset, μ.prob V v S = 1 := by
  have h := μ.expand hv (fun _ => 1)
  rw [μ.unit hv] at h
  simpa only [mul_one] using h.symm

theorem moment {X : Type} [Fintype X] {p : Law X} {k : ℕ} {M : ℝ}
    (hv : v ∈ V) (hM : 0 ≤ M) (f : Finset Site → X → ℝ)
    (h : ∀ S, μ.Possible V v S → Moment p k M (f S)) :
    Moment p k M (fun x => μ.mean V v fun S => f S x) := by
  let t := (V.erase v).powerset
  let w := μ.prob V v
  have hw (S : Finset Site) : 0 ≤ w S := μ.prob_nonneg hv S
  have he (x : X) :
      |μ.mean V v (fun S => f S x)|^k ≤ ∑ S ∈ t, w S * |f S x|^k := by
    rw [μ.expand hv]
    have hb : |∑ S ∈ t, w S * f S x| ≤ ∑ S ∈ t, w S * |f S x| :=
      (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun S _ => by rw [abs_mul,abs_of_nonneg (hw S)])
    exact (pow_le_pow_left₀ (abs_nonneg _) hb k).trans
      (Real.pow_arith_mean_le_arith_mean_pow t w (fun S => |f S x|) (fun S _ => hw S) (μ.total hv)
        (fun _ _ => abs_nonneg _) k)
  refine ⟨hM,(p.mean_mono he).trans ?_⟩
  rw [p.mean_sum t (fun S x => w S * |f S x|^k)]
  have ht : ∑ S ∈ t, w S = 1 := μ.total hv
  calc
    _ ≤ ∑ S ∈ t, w S * M^k := by
      refine sum_le_sum fun S _ => ?_
      rw [p.mean_const_mul]
      rcases (hw S).eq_or_lt with hz | hs
      · rw [← hz,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (h S hs).bound (hw S)
    _ = _ := by rw [← sum_mul,ht,one_mul]

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
