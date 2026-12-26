module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Column.Average
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Column.Jensen
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Column.Subgaussian

/-! The averaged lower bound on the same-sign charge from `center/pair.md`
(3), allowing a single logarithm instead of its square root. This uses only
the inverse-standard-deviation range of the longitudinal field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Column

open LeeYang Moderate Moderate.Compare Filter
open Large.Plane (energy magnet magnet_nonneg)
open scoped Topology

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N} {hab : a ≠ b}
  {J : E → ℝ} {g c : I → ℝ} {U : (I → Spin N) → ℝ}

variable (h : Easy hab J g U) (u v : E → I) (hc : ∀ i, 0 ≤ c i) (j : I)
include h hc

theorem column_scale (hj : 0 < mag (mean (energy a u v J g U)) a j)
    {R : ℝ} (hR : 0 < R) (hk : spread (mean (energy a u v J g U)) b c ≤ R^2) :
    let L := mean (energy a u v J g U)
    mag L a j * (L (projection c a) - 4*(1+Real.log (1/mag L a j))*R) ≤
      ∑ i, c i * test L a b i j := by
  intro L
  let F (σ : I → Spin N) := magnet a b u v J g σ j
  have hm : L F = mag L a j := mean_magnet h u v j
  have hf : Continuous F := continuous_magnet u v j
  have hb (σ) : F σ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨magnet_nonneg h.bond h.field σ j,magnet_le_one _ _ _ _ _ _ σ j⟩
  rw [← hm]
  refine le_trans ?_ (weighted_projection_le h u v hc j)
  refine weighted_lower (h.continuous_energy u v) hf (continuous_projection c a) hb
    (hj.trans_eq hm.symm) hR ?_
  have ht : |-(1/(4*R))| ≤ 1/(4*R) := by rw [abs_neg, abs_of_pos (by positivity)]
  have he := subgaussian h u v hc hR hk ht
  have hz : 16*R^2*(-(1/(4*R)))^2 = 1 := by field_simp; ring
  simpa only [hz] using he

theorem column (hj : 0 < mag (mean (energy a u v J g U)) a j) :
    let L := mean (energy a u v J g U)
    mag L a j * (L (projection c a) - 4*(1+Real.log (1/mag L a j))*√(spread L b c)) ≤
      ∑ i, c i * test L a b i j := by
  intro L
  let f (R : ℝ) := mag L a j * (L (projection c a) - 4*(1+Real.log (1/mag L a j))*R)
  have hf : Continuous f := by unfold f; fun_prop
  refine le_of_tendsto ((hf.tendsto (√(spread L b c))).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (√(spread L b c))))) ?_
  filter_upwards [self_mem_nhdsWithin] with R hR
  have he : √(spread L b c) < R := hR
  have hr := (Real.sqrt_nonneg _).trans_lt he
  exact column_scale h u v hc j hj hr (Real.sqrt_le_iff.mp he.le).2

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Column
end
