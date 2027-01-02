module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth.Shift
import Mathlib.Tactic.Linarith

/-! Continuous separated kernels can be read by arbitrary unit bumps. In particular this identifies the readings under relabelling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth

open Critical QFTInfra.Foundation Stress
open Critical.Interaction (Kernel Conformal)
open Multiple.Expansion.Window
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror
  coordinateFieldMirror_reflect_apply coordinateFieldMirror_reflect_isometry IsUnitBumpAt)
open Filter MeasureTheory Finset
open scoped RealInnerProductSpace Classical Topology

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}
    (hr : RepresentsCompactMoments Q K)
    (hs : ∀ n c, ContinuousOn (K n c) {x | Function.Injective x})

open Metric
open Fixed.Construction (isOpen_injective_config)

variable {n m : ℕ} {x : Config 2 n}

include hr hs

theorem bump (c : Fin n → Fin 2) (hx : Function.Injective x)
    (f : ℕ → Fin n → RealTest)
    (hf : ∀ m i, IsUnitBumpAt (f m i) (x i) (Rotation.radius m)) :
    Tendsto (fun m => mixedMoment Q (fun i => componentTest (c i) (f m i)))
      atTop (𝓝 (K n c x)) := by
  have hc := (hs n c).continuousAt ((isOpen_injective_config n).mem_nhds hx)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Metric.tendsto_nhds.mp hc.tendsto (ε/2) (half_pos hε))
  filter_upwards [Rotation.radius_tendsto.eventually_le_const hδ] with m hm
  have hu (i) := (hf m i).hasCompactSupport
  obtain ⟨hi,he⟩ := hr n c (f m) hu
  let W (y : Config 2 n) := ∏ i, f m i (y i)
  have hw : Integrable W := by
    have hW : Continuous W := continuous_finsetProd _ fun i _ =>
      (f m i).continuous.comp (continuous_apply i)
    refine hW.integrable_of_hasCompactSupport ?_
    refine (isCompact_pi_infinite (s := fun i => tsupport ⇑(f m i)) hu).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal ?_
        (isCompact_pi_infinite (s := fun i => tsupport ⇑(f m i)) hu).isClosed)
    intro y hy i
    exact subset_tsupport _ (prod_ne_zero_iff.mp (Function.mem_support.mp hy) i (mem_univ _))
  have hmass : (∫ y, W y) = 1 := by
    unfold W
    rw [integral_fintype_prod_volume_eq_prod]
    simp only [fun i => (hf m i).mass,prod_const_one]
  change dist (mixedMoment Q _) _ < ε
  rw [he,dist_eq_norm,← mul_one (K n c x),← hmass,← integral_const_mul,
    ← integral_sub hi (hw.const_mul _)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hw.const_mul (ε/2))
    (.of_forall fun y => ?_)) ?_
  · change ‖K n c y * W y - K n c x * W y‖ ≤ ε/2 * W y
    by_cases hy : W y = 0
    · simp [hy]
    have hmem : y ∈ closedBall x δ := by
      rw [mem_closedBall,dist_pi_le_iff hδ.le]
      exact fun i => (mem_closedBall.mp ((hf m i).support (prod_ne_zero_iff.mp hy i
        (mem_univ _)))).trans hm
    have hd : dist (K n c y) (K n c x) < ε/2 := hball hmem
    have hn : 0 ≤ W y := prod_nonneg fun i _ => (hf m i).nonneg _
    rw [← sub_mul,norm_mul,Real.norm_of_nonneg hn,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_right hd.le hn
  rw [integral_const_mul,hmass,mul_one]
  exact half_lt_self hε

theorem permute (c : Fin n → Fin 2) (hx : Function.Injective x) (e : Fin m ≃ Fin n) :
    K m (c ∘ e) (x ∘ e) = K n c x := by
  refine tendsto_nhds_unique
    (bump hr hs _ (hx.comp e.injective) (fun j i => Rotation.probes x j (e i))
      (fun j i => Rotation.probes_bump x j (e i)))
    ((bump hr hs c hx (Rotation.probes x) (Rotation.probes_bump x)).congr ?_)
  intro k
  refine integral_congr_ae (.of_forall fun ω => ?_)
  exact (Equiv.prod_comp e (fun i => ω (componentTest (N := 2) (c i)
    (Rotation.probes x k i)))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth
end
