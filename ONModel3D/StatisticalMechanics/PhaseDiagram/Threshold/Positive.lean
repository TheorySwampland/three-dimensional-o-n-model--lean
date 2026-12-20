module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Expansion

/-! Positivity of coordinate moments is preserved by insertion of a dot
product and by nonnegative combinations, continuity/star.md, lines 15–28. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open MeasureTheory QuantumFieldTheory.SpinField.Critical
open scoped InnerProductSpace

variable {T : Type} [Fintype T] {N : ℕ+}

def Pos (F : (T → Spin N) → ℝ) : Prop :=
  ∀ {n : ℕ} (l : Fin n → Fin N) (x : Fin n → T),
    0 ≤ ∫ η, monomial l x η * F η ∂spinProduct N T

variable {F : (T → Spin N) → ℝ}

theorem Pos.integral (hf : Pos F) : 0 ≤ ∫ η, F η ∂spinProduct N T := by
  simpa [monomial] using hf (n := 0) Fin.elim0 Fin.elim0

theorem Pos.dot (hf : Pos F) (hc : Continuous F) (u v : T) :
    Pos (fun η => ⟪(η u).val, (η v).val⟫_ℝ * F η) := by
  intro n l x
  let L (i : Fin N) : Fin (n+2) → Fin N := Fin.cons i (Fin.cons i l)
  let Y : Fin (n+2) → T := Fin.cons u (Fin.cons v x)
  have he (η : T → Spin N) :
      monomial l x η * (⟪(η u).val, (η v).val⟫_ℝ * F η) =
        ∑ i, monomial (L i) Y η * F η := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [L, Y, monomial, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, star_trivial]
    ac_rfl
  simp_rw [he]
  rw [integral_finsetSum (f := fun i η => monomial (L i) Y η * F η) _ fun i _ =>
    ((continuous_monomial (L i) Y).mul hc).integrable_of_hasCompactSupport (.of_compactSpace _)]
  exact Finset.sum_nonneg fun i _ => hf (L i) Y

theorem Pos.combination (hf : Pos F) (hc : Continuous F) {E : Type} [Fintype E]
    (u v : E → T) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) :
    Pos (fun η => (∑ e, J e * ⟪(η (u e)).val, (η (v e)).val⟫_ℝ) * F η) := by
  intro n l x
  let G (e : E) (η : T → Spin N) := ⟪(η (u e)).val, (η (v e)).val⟫_ℝ
  have hg (e : E) : Continuous (G e) := by
    unfold G
    fun_prop
  have he (η : T → Spin N) :
      monomial l x η * ((∑ e, J e * G e η) * F η) =
        ∑ e, J e * (monomial l x η * (G e η * F η)) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ac_rfl
  change 0 ≤ ∫ η, monomial l x η * ((∑ e, J e * G e η) * F η) ∂spinProduct N T
  simp_rw [he]
  rw [integral_finsetSum (f := fun e η => J e * (monomial l x η * (G e η * F η))) _ fun e _ =>
    ((continuous_monomial l x).mul ((hg e).mul hc)).integrable_of_hasCompactSupport
      (.of_compactSpace _) |>.const_mul _]
  refine Finset.sum_nonneg fun e _ => ?_
  rw [integral_const_mul]
  exact mul_nonneg (hJ e) (hf.dot hc (u e) (v e) l x)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
