module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Envelope.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Mask

import NonzeroQFT.AngularVolume

/-! # Joint removal of the collision band for pinned magnetic words -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open QFTInfra.Foundation MeasureTheory

open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open Filter
open scoped Topology

variable {n : ℕ} {p : ℝ} {K : Set (Config 2 (n+1))}

/-- The collision cutoff only sees the common center and the spectator
positions. Its weighted error tends to zero uniformly in the two shifts. -/
theorem twoVertex_collision (hp : 0 < p) (hp' : p < 3/2) (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ v : Point 2,
      |∫ z in K, (1 - collisionMask n j z) *
        ∏ i, twoVertex p v (z 0) (Fin.tail z) i| < ε := by
  let w := fun j (z : Config 2 (n+1)) => 1 - collisionMask n j z
  have hw (j : ℕ) : Continuous (fun z => (w j z)^2) :=
    (continuous_const.sub (collisionMask_cuts n j).1).pow 2
  refine twoVertex_test_small hp hp' hK (l := atTop) (w := w)
    (Eventually.of_forall fun j => (hw j).continuousOn.integrableOn_compact hK) ?_ hε
  have hh : IntegrableOn (fun _ : Config 2 (n+1) => (1:ℝ)) K :=
    integrableOn_const hK.measure_lt_top.ne
  have ht : Tendsto (fun j => ∫ z in K, (w j z)^2) atTop
      (𝓝 (∫ _z : Config 2 (n+1) in K, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun j => (hw j).aestronglyMeasurable) hh ?_ ?_
    · intro j
      filter_upwards with z
      have hb : collisionMask n j z ∈ Set.Icc (0:ℝ) 1 := pairMask_mem_Icc (n+1) j z
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (sub_nonneg.mpr hb.2) (sub_le_self _ hb.1)
    · filter_upwards [ae_restrict_of_ae (ae_injective_config (n+1))] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [pairMask_eventually_one hz] with j hj
      simp [w, collisionMask, hj]
  simpa only [integral_zero] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
