module

public import ONModel3D.StatisticalMechanics.Susceptibility.Section.Product

/-! Factor the finite cycles before passing to infinite time. This proves
additivity of the logarithmic transfer level for arbitrary identical copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Section

open MeasureTheory LeeYang Filter
open FixedCenter.Large.Cylinder (integral_curry)
open FixedCenter.Large.Charge
open scoped Topology

variable {N : ℕ+} {β : ℝ} {A S B : Type} [Fintype A] [Fintype S] [Fintype B]
  (e : A × S ≃ B)

theorem cycle_eq_integral (hβ : 0 ≤ β) (T : Turn N) (t : ℝ)
    (V : C(B → Spin N, ℝ)) (m : ℕ) :
    (cycle (prior B N) (layerKernel β (fun _ => T) (fun _ => t) V) m : ℂ) =
      ∫ σ, ring (layerKernel β (fun _ => T) (fun _ => t) V) (m+1) (Function.curry σ)
        ∂prior (Fin (m+1+1) × B) N := by
  rw [integral_curry]
  exact (integral_ring (layerKernel_hermitian hβ _ _) (layerKernel_positive hβ _ _) m).symm

theorem cycle_product (hβ : 0 ≤ β) (T : Turn N) (t : ℝ)
    (V : C(S → Spin N, ℝ)) (m : ℕ) :
    cycle (prior B N) (layerKernel β (fun _ => T) (fun _ => t) (copies e V)) m =
      cycle (prior S N) (layerKernel β (fun _ => T) (fun _ => t) V) m ^ Fintype.card A := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, cycle_eq_integral hβ, cycle_eq_integral hβ]
  refine Eq.trans ?_ (integral_product e (I := Fin (m+1+1))
    (fun σ => ring (layerKernel β (fun _ => T) (fun _ => t) V) (m+1) (Function.curry σ)))
  exact integral_congr_ae (Eventually.of_forall fun σ => ring_product e β T t V m (Function.curry σ))

theorem log_level_product (hβ : 0 ≤ β) (T : Turn N) (t : ℝ) (V : C(S → Spin N, ℝ)) :
    Real.log (level β (fun _ => T) (fun _ => t) (copies e V)) =
      Fintype.card A * Real.log (level β (fun _ => T) (fun _ => t) V) := by
  have hb := tendsto_log_cycle hβ (fun _ => T) (fun _ => t) (copies e V)
  have hs := (tendsto_log_cycle hβ (fun _ => T) (fun _ => t) V).const_mul (Fintype.card A : ℝ)
  refine tendsto_nhds_unique hb (hs.congr fun m => ?_)
  rw [cycle_product e hβ, Real.log_pow, mul_div_assoc]

/-- Changing the potential by at most `c` changes the logarithmic level
by at most `c`, independently of the imaginary angle. -/
theorem abs_log_level_sub_le (hβ : 0 ≤ β) (T : B → Turn N) (t : B → ℝ)
    {V W : C(B → Spin N, ℝ)} {c : ℝ} (h : ∀ σ, |V σ - W σ| ≤ c) :
    |Real.log (level β T t V) - Real.log (level β T t W)| ≤ c := by
  have bound (V W : C(B → Spin N, ℝ)) (h : ∀ σ, V σ ≤ W σ + c) :
      Real.log (level β T t V) ≤ c + Real.log (level β T t W) := by
    have hm := Real.log_le_log (level_pos hβ T t V) (level_potential_le T t h)
    rwa [Real.log_mul (Real.exp_pos c).ne' (level_pos hβ T t W).ne', Real.log_exp] at hm
  apply abs_sub_le_iff.mpr
  constructor
  · exact sub_le_iff_le_add.mpr (bound _ _ fun σ => by linarith only [(abs_le.mp (h σ)).2])
  · exact sub_le_iff_le_add.mpr (bound _ _ fun σ => by linarith only [(abs_le.mp (h σ)).1])

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Section
end
