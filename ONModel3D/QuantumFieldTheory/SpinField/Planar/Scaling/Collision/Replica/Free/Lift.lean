module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Probe

/-! A continuous family of observables varies uniformly on the compact
pair of angle samples. This permits the probe to use the actual finite
response kernel throughout the free-volume limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

open Filter MeasureTheory NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology

theorem mean_sub_le (ν : State) (F G : C(Sample Site, ℝ)) :
    ‖mean ν F - mean ν G‖ ≤ ‖F - G‖ := by
  have hi (f : C(Sample Site, ℝ)) :
      Integrable (fun s => f (angles s)) (ν.toMeasure.prod ν.toMeasure) :=
    (f.continuous.comp continuous_angles).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [mean, mean, ← integral_sub (hi F) (hi G)]
  refine (norm_integral_le_of_norm_le_const (C := ‖F - G‖) ?_).trans_eq (by simp)
  exact Eventually.of_forall fun s => (F - G).norm_coe_le_norm (angles s)

variable {ν : State} (hν : IsFreeBoundaryState betaChi ν)

include hν

/-- The finite kernel depends on both sites separately until the
infinite free state is reached. -/
theorem tendsto_edge :
    Tendsto (fun Λ => Bridge.freeResponse NonGaussian.Threshold.betaChi_pos.le Λ)
      atTop (𝓝 (edge ν)) := by
  rw [free_unique hν (XY.freeState_free NonGaussian.Threshold.betaChi_pos.le)]
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have he := Bridge.tendsto_freeResponse NonGaussian.Threshold.betaChi_pos.le
    (Ω := id) (l := atTop) (fun T => eventually_ge_atTop T) i j
  rw [← neg_sub i j, spinTwoPoint_neg (XY.freeState_stationary NonGaussian.Threshold.betaChi_pos.le)] at he
  exact he

variable {X : Type} [TopologicalSpace X] {F : X → Sample Site → ℝ}
    {c : Finset Site → X} {x : X}

theorem tendsto_mean_param (hF : Continuous (Function.uncurry F)) (hc : Tendsto c atTop (𝓝 x)) :
    Tendsto (fun Λ => mean (XY.freeLaw betaChi Λ) (F (c Λ))) atTop (𝓝 (mean ν (F x))) := by
  let A : C(X, C(Sample Site, ℝ)) := ContinuousMap.curry ⟨Function.uncurry F, hF⟩
  have ht : Tendsto (fun Λ => ‖A (c Λ) - A x‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self, norm_zero] using
      (((A.continuous.tendsto x).comp hc).sub_const (A x)).norm
  have hd := squeeze_zero_norm (fun Λ => mean_sub_le (XY.freeLaw betaChi Λ) (A (c Λ)) (A x)) ht
  have hs := hd.add (tendsto_mean hν (A x).continuous)
  simp only [sub_add_cancel, zero_add] at hs
  exact hs

theorem tendsto_insert_param (v : Dose) (P N : Legs) (hF : Continuous (Function.uncurry F))
    (hc : Tendsto c atTop (𝓝 x)) :
    Tendsto (fun Λ => insert (XY.freeLaw betaChi Λ) v P N (F (c Λ))) atTop
      (𝓝 (insert ν v P N (F x))) :=
  tendsto_mean_param hν (F := fun z s => word (spin s) P N * tilt v s * F z s)
    ((((continuous_word continuous_spin P N).mul (continuous_tilt v)).comp continuous_snd).mul hF) hc

theorem tendsto_block_param (v : Dose) (p n : List Site) (hF : Continuous (Function.uncurry F))
    (hc : Tendsto c atTop (𝓝 x)) :
    Tendsto (fun Λ => block (XY.freeLaw betaChi Λ) v p n (F (c Λ))) atTop
      (𝓝 (block ν v p n (F x))) :=
  tendsto_mean_param hν (F := fun z s =>
    word (folded s) (p.map (Prod.mk true)) (n.map (Prod.mk true)) * tilt v s * F z s)
    ((((continuous_word continuous_folded _ _).mul (continuous_tilt v)).comp continuous_snd).mul hF)
    hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
