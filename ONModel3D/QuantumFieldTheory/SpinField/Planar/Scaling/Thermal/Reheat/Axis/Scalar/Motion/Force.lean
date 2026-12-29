module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A compact velocity that is constant near each magnetic
insertion has continuous work on nearby point configurations,
even when the tensor is singular on the collision set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion

open Critical Filter MeasureTheory QFTInfra.Foundation
open scoped Topology ContDiff

abbrev Velocity := Fin 3 → Point 2 → ℝ

structure Solenoidal (v : Velocity) : Prop where
  smooth : ∀ j, ContDiff ℝ ∞ (v j)
  compact : ∀ j, HasCompactSupport (v j)
  divergence : ∀ x, (∑ i, fderiv ℝ (v i) x (Rotation.axis i)) = 0

def Regular (F : Entries) : Prop :=
  ∀ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2),
    Function.Injective (Fin.cons x y) → ∀ i j,
      ContinuousAt (fun p : Config 2 n × Point 2 => F n l p.1 i j p.2) (y,x)

variable {n : ℕ} {v : Velocity} {F : Entries} {y u : Config 2 n}

def zone (v : Velocity) (u : Config 2 n) :=
  {y : Config 2 n | Function.Injective y ∧
    ∀ k i, v i =ᶠ[𝓝 (y k)] fun _ => u k i}

theorem open_zone (v : Velocity) (u : Config 2 n) : IsOpen (zone v u) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have hv : ∀ᶠ z in 𝓝 y, ∀ k i, v i =ᶠ[𝓝 (z k)] fun _ => u k i :=
    eventually_all.mpr fun k => eventually_all.mpr fun i =>
      (continuous_apply k).continuousAt.eventually (hy.2 k i).eventually_nhds
  exact ((Stress.Fixed.Construction.isOpen_injective_config _).eventually_mem hy.1).and hv

def density (F : Entries) (l : Fin n → Fin 2) (v : Velocity) (y : Config 2 n) (x : Point 2) :=
  ∑ i, ∑ j, F n l y i j x * fderiv ℝ (v j) x (Rotation.axis i)

def force (F : Entries) (l : Fin n → Fin 2) (v : Velocity) (y : Config 2 n) :=
  ∫ x, density F l v y x

theorem continuous_density (h : Regular F) (l : Fin n → Fin 2) (hv : Solenoidal v)
    (hy : y ∈ zone v u) (x : Point 2) :
    ContinuousAt (density F l v).uncurry (y,x) := by
  by_cases hx : x ∈ Set.range y
  · obtain ⟨k,rfl⟩ := hx
    have he : ∀ᶠ z in 𝓝 (y k), ∀ j, fderiv ℝ (v j) z = 0 := by
      refine eventually_all.mpr fun j => ?_
      filter_upwards [((hy.2 k j).fderiv (𝕜 := ℝ))] with z hz
      exact hz.trans (fderiv_const_apply (𝕜 := ℝ) _)
    refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually he] with z hz
    change density F l v z.1 z.2 = 0
    simp only [density,hz,zero_apply,mul_zero,Finset.sum_const_zero]
  have hi := Fin.cons_injective_iff.mpr ⟨hx,hy.1⟩
  change ContinuousAt (fun p : Config 2 n × Point 2 => ∑ i, ∑ j, F n l p.1 i j p.2 *
    fderiv ℝ (v j) p.2 (Rotation.axis i)) (y,x)
  unfold ContinuousAt
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact (h l _ _ hi i j).mul
    ((((hv.smooth j).continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := Rotation.axis i))).comp continuous_snd).continuousAt

theorem continuous_force (h : Regular F) (l : Fin n → Fin 2) (hv : Solenoidal v) :
    ContinuousOn (force F l v) (zone v u) := by
  have hk : IsCompact (⋃ j, tsupport (v j)) := isCompact_iUnion fun j => hv.compact j
  refine continuousOn_integral_of_compact_support (f := density F l v) hk
    (fun p hp => (continuous_density h l hv hp.1 p.2).continuousWithinAt) ?_
  intro y x _ hx
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have he : x ∉ tsupport (fun z => fderiv ℝ (v j) z (Rotation.axis i)) :=
    fun h => hx (Set.mem_iUnion.mpr ⟨j,tsupport_fderiv_apply_subset ℝ _ h⟩)
  exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
    (f := fun z => fderiv ℝ (v j) z (Rotation.axis i)) he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion
end
