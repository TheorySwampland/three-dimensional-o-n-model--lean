module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Pair

/-! Ordinary magnetic locality can be tested using single-colour
monomials whose supports avoid the inversion centre. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open MeasureTheory Filter
open scoped Topology InnerProductSpace
open Critical QFTInfra.Foundation
open Critical.Interaction (Kernel)

variable {μ : FieldLaw 2} {K : Kernel 2} {n : ℕ} {x : Point 2}
open Scaling.FirstZero Scaling.Collision

variable {r : ℝ}

theorem inside_component (i : Fin 2) {f : RealTest}
    (hf : HasCompactSupport ⇑f)
    (hs : ∀ y ∈ tsupport ⇑f, Critical.Interaction.radius (y-x) < r) :
    Inside x r (componentTest (N := 2) i f) := by
  let g := fun a : ℝ => a • EuclideanSpace.single i (1:ℝ)
  have hz : g 0 = 0 := zero_smul _ _
  exact ⟨hf.comp_left hz, fun y hy => hs y (tsupport_comp_subset hz f hy)⟩

theorem punctured_subset (x : Point 2) (r : ℝ) (μ : FieldLaw 2) :
    punctured x r μ ⊆ monomial x r μ := by
  rintro P ⟨n,l,f,hf,hP⟩
  exact ⟨n, fun i => componentTest (l i) (f i),
    fun i => inside_component (l i) (hf i).1 (hf i).2.2, hP⟩

theorem color_mem (hm : HasProducts μ) (h : RepresentsCompactMoments μ K)
    (l : Fin n → Fin 2) (f : Fin n → RealTest) (hf : ∀ i, HasCompactSupport ⇑(f i))
    (hs : ∀ i y, y ∈ tsupport ⇑(f i) → Critical.Interaction.radius (y-x) < r) :
    color hm l f ∈ (Submodule.span ℝ (punctured x r μ)).topologicalClosure := by
  let g := fun j i => excise x j (f i) (hf i)
  have ht := color_tendsto hm h l (g := g) (f := f) (x := x) (fun i => approximates_excise (hf i))
  refine mem_closure_of_tendsto ht (Eventually.of_forall fun j => Submodule.subset_span ?_)
  refine ⟨n,l,g j,fun i => ?_,product_ae hm _⟩
  exact ⟨excise_compact x j _ _, excise_avoids x j _ _,
    fun y hy => hs i y (excise_support x j _ _ hy)⟩

/-- One may impose both a single colour at each slot and a positive
gap between its support and the inversion centre. -/
theorem localSpace_eq_punctured (hm : RegularLaw μ) (h : RepresentsCompactMoments μ K)
    (x : Point 2) (r : ℝ) :
    localSpace μ x r = (Submodule.span ℝ (punctured x r μ)).topologicalClosure := by
  refine le_antisymm ?_ (Submodule.topologicalClosure_mono
    (Submodule.span_mono (punctured_subset x r μ)))
  unfold localSpace
  refine Submodule.topologicalClosure_minimal _ ?_ isClosed_closure
  refine Submodule.span_le.mpr ?_
  rintro Y ⟨n,f,hs,he⟩
  have hy : Y = product hm.products f := by
    apply Lp.ext
    filter_upwards [he, product_ae hm.products f] with ω hω hv
    exact hω.trans hv.symm
  rw [hy, product_component]
  refine Submodule.sum_mem _ (fun l _ => ?_)
  refine color_mem hm.products h l (fun i => projectTest (N := 2) (l i) (f i))
    (fun i => hasCompactSupport_projectTest (hs i).1 _) ?_
  exact fun i y hy => (hs i).2 y (tsupport_projectTest_subset (N := 2) (l i) _ hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
