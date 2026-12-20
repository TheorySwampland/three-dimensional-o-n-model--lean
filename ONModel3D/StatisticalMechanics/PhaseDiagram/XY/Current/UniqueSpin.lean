module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Unique
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergenceSector
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PureTwoPoint

/-! For the planar model, nonnegative dipole sectors and domination by
the aligned pure state control the free two-point function. Thus zero
magnetization gives decay of the free mean square on centered boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {β : ℝ}

theorem spinState_twoPoint_nonneg (c : Colour) (hβ : 0 ≤ β) (z : Site) :
    0 ≤ spinTwoPoint (spinState c β) z := by
  have ht := ((continuous_spinTwoPoint 2 z).tendsto _).comp
    (tendsto_spinLaw c hβ eventually_subset_box)
  apply ge_of_tendsto ht
  filter_upwards [eventually_subset_box {0,z}] with r hr
  let i : ↥(box r) := ⟨0,hr (by simp)⟩
  let j : ↥(box r) := ⟨z,hr (by simp)⟩
  have hs := hasSum_divergenceMass_dipole c β i j
  exact (tsum_nonneg (divergenceMass_nonneg c hβ (dipole i j))).trans_eq hs.tsum_eq

theorem moment_dipole_real {Λ : Finset Site} (x y : ↥Λ)
    (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    (moment ν (integerCharge (dipole x y))).re =
      ∫ σ, ⟪(σ x.val).val,(σ y.val).val⟫_ℝ ∂ν.toMeasure := by
  rw [integerCharge_dipole,← readings_charge_one,readings]
  apply integral_congr_ae
  filter_upwards with σ
  rw [inner_eq]
  change re (point (σ x.val) / point (σ y.val) * 1) = _
  rw [mul_one]

theorem twoPoint_le_plus (hβ : 0 ≤ β) {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hg : IsGibbsState β ν) (z : Site) :
    |spinTwoPoint ν z| ≤ spinTwoPoint (plusState β) z := by
  let i : ↥({0,z} : Finset Site) := ⟨0,by simp⟩
  let j : ↥({0,z} : Finset Site) := ⟨z,by simp⟩
  let p := integerCharge (dipole i j)
  have hb := (Complex.abs_re_le_norm (moment ν p)).trans
    ((plus_dominates β).norm_le hβ le_rfl hg p)
  unfold p at hb
  rw [moment_dipole_real,moment_dipole_real] at hb
  exact hb

theorem tendsto_plus_twoPoint (hβ : 0 ≤ β) (hm : spontaneousMagnetization 2 β = 0) :
    Tendsto (spinTwoPoint (plusState β)) cofinite (𝓝 0) := by
  have h := tendsto_spinTwoPoint_of_pure (plus_stationary hβ) (plus_pure hβ) (plus_gibbs β)
  simpa only [plus_length hβ,hm,sq,zero_mul] using h

theorem tendsto_free_twoPoint (hβ : 0 ≤ β) (hm : spontaneousMagnetization 2 β = 0) :
    Tendsto (spinTwoPoint (freeState β)) cofinite (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_plus_twoPoint hβ hm)
    (spinState_twoPoint_nonneg .blue hβ)
    (fun z => (le_abs_self _).trans (twoPoint_le_plus hβ (freeState_gibbs β) z))

theorem tendsto_free_pairAverage (hβ : 0 ≤ β) (hm : spontaneousMagnetization 2 β = 0) :
    Tendsto (fun r => pairAverage (spinTwoPoint (freeState β)) (box r)) atTop (𝓝 0) :=
  tendsto_box_pairAverage (abs_spinTwoPoint_le_one _) (tendsto_free_twoPoint hβ hm)

theorem product_twoPoint_le_free (hβ : 0 ≤ β) (z : Site) :
    2 * spinTwoPoint (plusState β) z * spinTwoPoint (freeState β) z ≤
      2 * spinTwoPoint (freeState β) z :=
  mul_le_mul_of_nonneg_right (mul_le_of_le_one_right zero_le_two
    ((le_abs_self _).trans (abs_spinTwoPoint_le_one _ z))) (spinState_twoPoint_nonneg .blue hβ z)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current
end
