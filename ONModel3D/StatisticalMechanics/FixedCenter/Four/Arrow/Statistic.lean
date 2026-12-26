module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow.Moment

/-! Inserting finite linear statistics in the conserved arrow expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow

open Finset PhaseDiagram
open Five.Angular (Flow atom Z F mass)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V} {J t : E → ℝ}

variable {f g : Flow E → ℝ}

theorem moment.atom_sum (hf : moment u v J t f) (hJ : ∀ e, 0 ≤ J e) :
    HasSum (fun m => atom u v J t m * f m) (avg u v J t f * Z u v J t 1) := by
  refine (hf.hasSum.mul_right (Z u v J t 1)).congr_fun fun m => ?_
  rw [law_eq, mul_right_comm _ _ (Z _ _ _ _ _), div_mul_cancel₀ _ (Z_pos _ _ hJ _).ne']

theorem moment.sum {S : Type} {s : Finset S} {f : S → Flow E → ℝ}
    (hf : ∀ i ∈ s, moment u v J t (f i)) :
    moment u v J t (fun m => ∑ i ∈ s, f i m) := by
  refine ((hasSum_sum (f := fun i m => law u v J t m * f i m)
    (fun i hi => (hf i hi).hasSum)).congr_fun fun _ => ?_).summable
  exact mul_sum _ _ _

theorem avg_sum {S : Type} {s : Finset S} {f : S → Flow E → ℝ}
    (hf : ∀ i ∈ s, moment u v J t (f i)) :
    avg u v J t (fun m => ∑ i ∈ s, f i m) = ∑ i ∈ s, avg u v J t (f i) :=
  ((hasSum_sum (f := fun i m => law u v J t m * f i m)
    (fun i hi => (hf i hi).hasSum)).congr_fun fun _ => mul_sum _ _ _).tsum_eq

theorem moment_load (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t r : E → ℝ) :
    moment u v J t (load r) :=
  moment.sum (f := fun e m => (total m e : ℝ) * r e) (s := univ)
    fun _ _ => (moment_total u v hJ t _).mul_const _

theorem avg_load (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t r : E → ℝ) :
    avg u v J t (load r) = ∑ e, mean u v J t e * r e := by
  unfold load
  rw [avg_sum (f := fun e m => (total m e : ℝ) * r e)
    (fun _ _ => (moment_total u v hJ t _).mul_const _)]
  exact sum_congr rfl fun _ _ => avg_mul_const _ _ _ _ _ _

theorem moment_total_load (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t r : E → ℝ) (k : E) :
    moment u v J t (fun m => (total m k : ℝ) * load r m) := by
  simp only [load, mul_sum, ← mul_assoc]
  exact moment.sum (f := fun e m => (total m k : ℝ) * total m e * r e)
    fun e _ => (moment_mul (f := fun m => total m k) (g := fun m => total m e)
      (moment_total_sq u v hJ t k) (moment_total_sq u v hJ t e)).mul_const _

theorem avg_nonneg (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ)
    (hf : ∀ m, 0 ≤ f m) : 0 ≤ avg u v J t f :=
  tsum_nonneg fun m => mul_nonneg (law_nonneg _ _ hJ _ m) (hf m)

theorem avg_mono (hJ : ∀ e, 0 ≤ J e) (hf : moment u v J t f) (hg : moment u v J t g)
    (h : ∀ m, f m ≤ g m) : avg u v J t f ≤ avg u v J t g :=
  hasSum_le (fun m => mul_le_mul_of_nonneg_left (h m) (law_nonneg _ _ hJ _ m)) hf.hasSum hg.hasSum

theorem avg_congr (h : ∀ m, atom u v J t m ≠ 0 → f m = g m) :
    avg u v J t f = avg u v J t g := by
  refine tsum_congr fun m => ?_
  rw [law_eq]
  by_cases hz : atom u v J t m = 0
  · rw [hz, zero_div, zero_mul, zero_mul]
  rw [h m hz]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow
end
