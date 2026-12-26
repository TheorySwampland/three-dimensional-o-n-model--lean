module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Setup
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual

/-! Use the weak-star compact dual ball to take all scalar limits
simultaneously. Riesz representation preserves the diagonal bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak

open Filter
open scoped Topology InnerProductSpace

theorem weak {ι : Type*} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : Ultrafilter ι) {f : ι → E} {c : ℝ}
    (hc : ∀ᶠ i in (L : Filter ι), ⟪f i,f i⟫_ℝ ≤ c) :
    ∃ v : E, (∀ x : E, Tendsto (fun i => ⟪f i,x⟫_ℝ) (L : Filter ι) (𝓝 ⟪v,x⟫_ℝ)) ∧
      ⟪v,v⟫_ℝ ≤ c := by
  simp only [real_inner_self_eq_norm_sq] at hc ⊢
  let d (i : ι) : WeakDual ℝ E := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E (f i))
  have hd : WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) (Real.sqrt c) ∈
      L.map d := by
    refine Ultrafilter.mem_map.mpr (hc.mono fun i hi => ?_)
    change dist (InnerProductSpace.toDual ℝ E (f i)) 0 ≤ Real.sqrt c
    rw [dist_zero_right, LinearIsometryEquiv.norm_map]
    exact Real.le_sqrt_of_sq_le hi
  obtain ⟨g,hg,ht⟩ :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) (Real.sqrt c)).ultrafilter_le_nhds' _ hd
  rw [Ultrafilter.coe_map] at ht
  obtain ⟨v,hv⟩ := (InnerProductSpace.toDual ℝ E).surjective g.toStrongDual
  refine ⟨v,fun x => ?_,?_⟩
  · have hx := ((WeakDual.eval_continuous (𝕜 := ℝ) x).tendsto g).comp
      (show Tendsto d (L : Filter ι) (𝓝 g) from ht)
    change Tendsto (fun i => ⟪f i,x⟫_ℝ) (L : Filter ι) (𝓝 (g.toStrongDual x)) at hx
    rwa [← hv, InnerProductSpace.toDual_apply_apply] at hx
  · obtain ⟨i,hi⟩ := hc.exists
    change dist g.toStrongDual 0 ≤ Real.sqrt c at hg
    rwa [dist_zero_right, ← hv, LinearIsometryEquiv.norm_map,
      Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hi)] at hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak
