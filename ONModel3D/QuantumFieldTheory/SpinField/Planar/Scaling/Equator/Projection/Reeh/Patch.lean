module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Propagation.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Word

/-! Translate an arbitrary one-point patch to the origin for local
tensor determination, then return to the original coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh

open Critical QFTInfra.Foundation
open Critical.Rotation (productTest productTest_apply)
open scoped Topology

variable {n : ℕ} {D : Set (Point 2)} {a : Point 2}

theorem patch (v : Test 2 n →L[ℂ] ℂ) (hd : D ∈ 𝓝 a)
    (hz : ∀ f : Fin n → RealTest, (∀ i, Inside D (f i)) → v (productTest f) = 0) :
    ∃ V ∈ 𝓝 (fun _ : Fin n => a), ∀ t : Test 2 n, tsupport ⇑t ⊆ V → v t = 0 := by
  let y : Config 2 n := fun _ => a
  let T : Test 2 n →L[ℂ] Test 2 n := SchwartzMap.compSubConstCLM ℂ y
  have hu : (fun x => x + a) ⁻¹' D ∈ 𝓝 0 :=
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (by simpa using hd)
  obtain ⟨U, hU, hv⟩ := Propagation.tensor_zero (v.comp T) hu (by
    intro f hc hs
    let g := fun i => SchwartzMap.compSubConstCLM ℝ a (f i)
    have he : T (productTest f) = productTest g := by
      refine SchwartzMap.ext fun z => ?_
      simp only [T, SchwartzMap.compSubConstCLM_apply, productTest_apply, g, Pi.sub_apply, y]
    rw [ContinuousLinearMap.comp_apply, he]
    refine hz g fun i => ⟨(hc i).comp_homeomorph (Homeomorph.subRight a), ?_⟩
    intro x hx
    have hh : x - a ∈ tsupport ⇑(f i) :=
      tsupport_comp_subset_preimage ⇑(f i) (continuous_id.sub continuous_const) hx
    have hh' : x - a + a ∈ D := hs i hh
    rwa [sub_add_cancel] at hh')
  have hV : (fun z => z - y) ⁻¹' U ∈ 𝓝 y :=
    (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
      (show U ∈ 𝓝 (y - y) by rw [sub_self]; exact hU)
  refine ⟨_, hV, ?_⟩
  intro t ht
  let g := SchwartzMap.compSubConstCLM ℂ (-y) t
  have he : T g = t := by
    refine SchwartzMap.ext fun z => ?_
    simp only [T, g, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, sub_add_cancel]
  have hs : tsupport ⇑g ⊆ U := by
    intro x hx
    have hh : x - -y ∈ tsupport ⇑t :=
      tsupport_comp_subset_preimage ⇑t (continuous_id.sub continuous_const) hx
    have hh' : x - -y - y ∈ U := ht hh
    rwa [sub_neg_eq_add, add_sub_cancel_right] at hh'
  exact (congrArg v he.symm).trans (hv g hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh
end
