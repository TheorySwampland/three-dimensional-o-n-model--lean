module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Physical
public import Mathlib.Order.Filter.Curry

/-! The Ward differences may be evaluated at a positive physical
step which tends to zero only after the mesh limit. Projecting the
refined ultrafilter back to the mesh recovers the given ultrafilter,
so there is no change in the limiting angular test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open Filter QFTInfra.Foundation
open scoped Topology
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {E J ι κ : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [Fintype J]
    {U : Ultrafilter ι} {V : Ultrafilter (κ × ι)} {m : Filter κ}
    {f : ℝ → ι → ℝ} {x : ℝ}

omit [NormedAddCommGroup E] [MeasurableSpace E] [Fintype J] in
theorem mesh_projection (hV : (V : Filter (κ × ι)) ≤ m.curry (U : Filter ι)) :
    Filter.map Prod.snd (V : Filter (κ × ι)) = (U : Filter ι) :=
  U.unique (tendsto_snd.mono_left (hV.trans curry_le_prod))

theorem Around.project (h : Around E J (V : Filter (κ × ι)) (fun u z => f u z.2) x)
    (hV : (V : Filter (κ × ι)) ≤ m.curry (U : Filter ι)) :
    Around E J (U : Filter ι) f x := by
  obtain ⟨ν,c,B,A,δ,R,r,M,K,G,hg,hr,hu,hA,hδ,hR,hw,he⟩ := h
  refine ⟨ν,c,B,A,δ,R,r,M,K,G,hg,hr,hu,hA,hδ,hR,hw,?_⟩
  intro t ht
  rw [← mesh_projection hV,tendsto_map'_iff]
  exact he t ht

namespace Parallel

variable {W : ι → Stress.Fixed.Observable}

def NestedWard (U : Ultrafilter ι) (W : ι → Stress.Fixed.Observable) (f : ℝ → ι → ℝ) (x : ℝ) : Prop :=
  ∃ V : Ultrafilter (ℝ × ι), (V : Filter (ℝ × ι)) ≤ (𝓝[>] (0:ℝ)).curry (U : Filter ι) ∧
    VerticalWard V (fun z => z.1⁻¹) (fun z => W z.2) (fun u z => f u z.2) x

theorem NestedWard.around (h : NestedWard U W f x) (ht : Current.BoundedTwist)
    (hw : ∀ i, TestBound (W i) 1) :
    Around (Point 2) (Fin 3) (U : Filter ι) f x := by
  obtain ⟨V,hV,hv⟩ := h
  have hs : Tendsto (fun z : ℝ × ι => z.1⁻¹) (V : Filter (ℝ × ι)) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_fst.mono_left (hV.trans curry_le_prod))
  exact (hv.around ht hs (fun z => hw z.2)).project hV

end Parallel
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
end
