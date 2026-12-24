module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Gain

/-! The bounds for the gain in the exchange model on a graph and on finite
quotients of the lattice, for one plane and for several orthogonal planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)

variable {N : ℕ+} {i j : Fin N}

section Graph

variable {I E : Type} [Fintype I] [Fintype E] {u v : E → I} {J : E → ℝ}

theorem energy_exchange (c : Fin N) :
    energy c u v J 0 (fun _ : I → Spin N => 0) = exchange u v J := by
  funext σ
  simp [energy, projection]

omit [Fintype I] in
theorem visible_zero (hij : i ≠ j) : Visible hij (fun _ : I → Spin N => 0) := fun _ _ => rfl

theorem exchange_gain_nonneg (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) :
    0 ≤ gain u v J i j (exchange u v J) t := by
  have h := gain_nonneg (u := u) (v := v) hij hJ (visible_zero hij) continuous_const t
  rwa [energy_exchange] at h

theorem exchange_curvature_nonneg (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) :
    0 ≤ curvature u v J i j (exchange u v J) t := by
  have h := curvature_nonneg (u := u) (v := v) hij hJ (visible_zero hij) continuous_const t
  rwa [energy_exchange] at h

theorem exchange_curvature_le (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) :
    curvature u v J i j (exchange u v J) t / 2 ≤ gain u v J i j (exchange u v J) t := by
  have h := half_curvature_le_gain (u := u) (v := v) hij hJ (visible_zero hij) continuous_const t
  rwa [energy_exchange] at h

theorem exchange_sum_curvature_le {L : Type} [Fintype L] (P : Family N L) (hJ : ∀ e, 0 ≤ J e)
    (t : L → E → ℝ) (c : Fin N) :
    (∑ l, curvature u v J (P.first l) (P.second l) (exchange u v J) (t l)) / 2 ≤
      Real.log (familyRatio P u v J (exchange u v J) t) := by
  have h := sum_curvature_le_log (u := u) (v := v) P hJ (fun l => visible_zero (P.ne l))
    continuous_const t c
  rwa [energy_exchange] at h

end Graph

section Quotient

variable {T : Type} [AddCommGroup T] [Fintype T] {β : ℝ}

theorem action_eq (β : ℝ) (p : Site →+ T) :
    action (N := N) β p = exchange Prod.fst (target p) (fun _ => β) := by
  funext σ
  rw [action, torusEnergy, exchange, Finset.mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _

theorem torusGain_nonneg (hβ : 0 ≤ β) (hij : i ≠ j) (p : Site →+ T) (a : T × Fin 3 → ℝ) :
    0 ≤ torusGain β p i j a := by
  rw [torusGain, action_eq]
  exact exchange_gain_nonneg hij (fun _ => hβ) a

theorem torusCurvature_nonneg (hβ : 0 ≤ β) (hij : i ≠ j) (p : Site →+ T) (a : T × Fin 3 → ℝ) :
    0 ≤ torusCurvature β p i j a := by
  rw [torusCurvature, action_eq]
  exact exchange_curvature_nonneg hij (fun _ => hβ) a

theorem torusCurvature_le_gain (hβ : 0 ≤ β) (hij : i ≠ j) (p : Site →+ T) (a : T × Fin 3 → ℝ) :
    torusCurvature β p i j a / 2 ≤ torusGain β p i j a := by
  rw [torusGain, torusCurvature, action_eq]
  exact exchange_curvature_le hij (fun _ => hβ) a

theorem torus_sum_curvature_le {L : Type} [Fintype L] (P : Family N L) (hβ : 0 ≤ β)
    (p : Site →+ T) (a : L → T × Fin 3 → ℝ) (c : Fin N) :
    (∑ l, torusCurvature β p (P.first l) (P.second l) (a l)) / 2 ≤
      Real.log (familyRatio P Prod.fst (target p) (fun _ => β) (action β p) a) := by
  simp only [torusCurvature, action_eq]
  exact exchange_sum_curvature_le P (fun _ => hβ) a c

end Quotient

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
