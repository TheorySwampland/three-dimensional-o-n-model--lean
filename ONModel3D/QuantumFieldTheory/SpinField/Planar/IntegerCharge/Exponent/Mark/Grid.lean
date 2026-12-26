module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Third

/-! On every finite free graph the two labelled partners have total
mass bounded by the infinite-volume four-point function. Relabelling
the three separated marks before comparison keeps the same bound
for every ordering of the marks. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark

open NonGaussian NonGaussian.Bridge Scaling.Collision MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram.XY (fourier)
open Bridge.Occupation (time time_bound time_measurable)

variable {Λ Y : Finset Site} {ν : State} {ρ : Fusion.Slope} {r : ℕ} {L : ℝ}

local notation "G" => freeGraph Threshold.betaChi_pos.le Λ

theorem bound (hν : IsFreeBoundaryState betaChi ν) (x t u v : ↥Λ) :
    (paired G x t u v).real Set.univ ≤ Split.U ν x.val t.val u.val v.val := by
  rw [mass]
  refine (Occupation.full hν _).trans_eq ?_
  simp only [map_div, map_mul, Arm.relabel_evaluation]
  rfl

theorem grid (hν : IsFreeBoundaryState betaChi ν) (x t u v : ↥Λ)
    (j : Site → ↥Λ) (hj : ∀ y ∈ Y, (j y).val = y) (hL : 0 ≤ L)
    (hc : Charges ρ ν x.val t.val u.val v.val Y r L) :
    NearLeg.MarkedLaw (paired G x t u v) (fun y => time (j y)) Y 3 r ρ.val
      (max (12*L) (Split.U ν x.val t.val u.val v.val)) := by
  refine ⟨fun _ _ => time_measurable _, fun _ _ => time_bound _, ?_, ?_⟩
  · intro y _
    refine le_trans (integral_mono_of_nonneg
      (Eventually.of_forall fun s => pow_nonneg (time_bound (j y) s).1 3)
      (integrable_const (1 : ℝ))
      (Eventually.of_forall fun s => pow_le_one₀ (time_bound (j y) s).1
        (time_bound (j y) s).2)) ?_
    rw [integral_const, smul_eq_mul, mul_one]
    exact (bound hν x t u v).trans (le_max_right _ _)
  intro l hl hr f hf hd
  have hb (σ : Equiv.Perm (Fin 3)) :
      fourier (G).charge (G).coupling
        (triple x t u v (j (f (σ 0))) (j (f (σ 1))) (j (f (σ 2)))) ≤
          L * ((l : ℝ)^(-ρ.val))^3 := by
    refine (Occupation.full hν _).trans ?_
    simp only [triple, map_div, map_mul, map_pow, Arm.relabel_evaluation, hj _ (hf _)]
    exact hc l hl hr _ (hf (σ 0)) _ (hf (σ 1)) _ (hf (σ 2))
      (hd (σ.injective.ne (by decide))) (hd (σ.injective.ne (by decide)))
      (hd (σ.injective.ne (by decide)))
  refine (third G x t u v (j ∘ f) hb).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul (le_max_left _ _) le_rfl (by positivity)
    ((mul_nonneg (by norm_num : (0:ℝ) ≤ 12) hL).trans (le_max_left ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark
