module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointVector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Nonzero

/-! Recover every separated point value from compact magnetic moments using independent unit bumps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Filter Metric
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open Fixed.Construction (isOpen_injective_config)
open scoped Topology ContDiff

variable {n : ℕ} {x : Config 2 n}

def Smooth (K : Kernel 2) : Prop :=
  ∀ m a, ContDiffOn ℝ ∞ (K m a) {y | Function.Injective y}

theorem bump_limit (h : RepresentsCompactMoments Q K) (hs : Smooth K)
    (a : Fin n → Fin 2) (hx : Function.Injective x)
    (f : ℕ → Fin n → RealTest)
    (hf : ∀ m j, IsUnitBumpAt (f m j) (x j) (Rotation.radius m)) :
    Tendsto (fun m => mixedMoment Q (fun j => componentTest (a j) (f m j)))
      atTop (𝓝 (K n a x)) := by
  have hc := (hs n a).continuousOn.continuousAt ((isOpen_injective_config n).mem_nhds hx)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Metric.tendsto_nhds.mp hc.tendsto (ε/2) (half_pos hε))
  filter_upwards [Rotation.radius_tendsto.eventually_le_const hδ] with m hm
  have hu (j) : HasCompactSupport ⇑(f m j) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      (Current.Lattice.Identify.bump_support (hf m j))
  obtain ⟨hi,he⟩ := h n a (f m) hu
  let W (y : Config 2 n) := ∏ j, f m j (y j)
  have hw : Integrable W := by
    have hW : Continuous W := continuous_finsetProd _ fun i _ =>
      (f m i).continuous.comp (continuous_apply i)
    refine hW.integrable_of_hasCompactSupport ?_
    refine (isCompact_pi_infinite (s := fun i => tsupport ⇑(f m i)) hu).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal ?_
        (isCompact_pi_infinite (s := fun i => tsupport ⇑(f m i)) hu).isClosed)
    intro y hy j
    exact subset_tsupport _ (Finset.prod_ne_zero_iff.mp (Function.mem_support.mp hy)
      j (Finset.mem_univ _))
  have hmass : (∫ y, W y) = 1 := by
    unfold W
    rw [integral_fintype_prod_volume_eq_prod]
    simp only [fun j => (hf m j).mass,Finset.prod_const_one]
  change dist (mixedMoment Q _) _ < ε
  rw [he,dist_eq_norm,← mul_one (K n a x),← hmass,← integral_const_mul,
    ← integral_sub hi (hw.const_mul _)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hw.const_mul (ε/2))
    (.of_forall fun y => ?_)) ?_
  · change ‖K n a y * W y - K n a x * W y‖ ≤ ε/2 * W y
    by_cases hy : W y = 0
    · simp [hy]
    have hmem : y ∈ closedBall x δ := by
      rw [mem_closedBall,dist_pi_le_iff hδ.le]
      exact fun j => (mem_closedBall.mp ((hf m j).support (Finset.prod_ne_zero_iff.mp hy j
        (Finset.mem_univ _)))).trans hm
    have hd : dist (K n a y) (K n a x) < ε/2 := hball hmem
    have hn : 0 ≤ W y := Finset.prod_nonneg fun j _ => (hf m j).nonneg _
    rw [← sub_mul,norm_mul,Real.norm_of_nonneg hn,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_right hd.le hn
  rw [integral_const_mul,hmass,mul_one]
  exact half_lt_self hε

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
