module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Path.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh.Local

/-! Totality for independent one-point neighbourhoods at every position
in a word. Translate each factor separately for tensor determination and
use the forward spectral support of the full joint distribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Path

open Critical QFTInfra.Foundation Filter MeasureTheory Set
open Projection (Inside)
open Chart (domain hyper polar face Image Admissible)
open Tube (Windows kernel slot wave centre)
open scoped Real ContDiff Topology
open QFTInfra.WightmanAxiom
open Critical.Rotation (productTest productTest_apply)
open scoped InnerProductSpace

variable {n : ℕ} {D : Fin n → Set (Point 2)} {y : Config 2 n}

theorem separate_patch (v : Test 2 n →L[ℂ] ℂ) (hd : ∀ i, D i ∈ 𝓝 (y i))
    (hz : ∀ f : Fin n → RealTest, (∀ i, Inside (D i) (f i)) → v (productTest f) = 0) :
    ∃ V ∈ 𝓝 y, ∀ t : Test 2 n, tsupport ⇑t ⊆ V → v t = 0 := by
  let T : Test 2 n →L[ℂ] Test 2 n := SchwartzMap.compSubConstCLM ℂ y
  have hu : (⋂ i, (fun x => x + y i) ⁻¹' D i) ∈ 𝓝 0 :=
    iInter_mem.mpr fun i => (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hd i)
  obtain ⟨U,hU,hv⟩ := Projection.Propagation.tensor_zero (v.comp T) hu (by
    intro f hc hs
    let g := fun i => SchwartzMap.compSubConstCLM ℝ (y i) (f i)
    have he : T (productTest f) = productTest g := by
      refine SchwartzMap.ext fun z => ?_
      simp only [T,SchwartzMap.compSubConstCLM_apply,productTest_apply,g,Pi.sub_apply]
    rw [ContinuousLinearMap.comp_apply,he]
    refine hz g fun i => ⟨(hc i).comp_homeomorph (Homeomorph.subRight (y i)),?_⟩
    intro x hx
    have hh : x - y i ∈ tsupport ⇑(f i) :=
      tsupport_comp_subset_preimage ⇑(f i) (continuous_id.sub continuous_const) hx
    have hh' : x - y i + y i ∈ D i := mem_iInter.mp (hs i hh) i
    rwa [sub_add_cancel] at hh')
  have hV : (fun z => z - y) ⁻¹' U ∈ 𝓝 y :=
    (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
      (show U ∈ 𝓝 (y - y) by rw [sub_self]; exact hU)
  refine ⟨_,hV,fun t ht => ?_⟩
  let g := SchwartzMap.compSubConstCLM ℂ (-y) t
  have he : T g = t := by
    refine SchwartzMap.ext fun z => ?_
    simp only [T,g,SchwartzMap.compSubConstCLM_apply,sub_neg_eq_add,sub_add_cancel]
  have hs : tsupport ⇑g ⊆ U := by
    intro x hx
    have hh : x - -y ∈ tsupport ⇑t :=
      tsupport_comp_subset_preimage ⇑t (continuous_id.sub continuous_const) hx
    have hh' : x - -y - y ∈ U := ht hh
    rwa [sub_neg_eq_add,add_sub_cancel_right] at hh'
  exact (congrArg v he.symm).trans (hv g hs)

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (hr : A.IsRegular) (ha : ∀ i, A.adjoint i = i) (hw : A.Represents W)
    (hW : IsWightmanMultiplet W)

include hW in
theorem joint_zero (l : Fin n → Fin 2) (x : E) (hd : ∀ i, D i ∈ 𝓝 (y i))
    (h : ∀ g : Fin n → RealTest, (∀ i, Inside (D i) (g i)) → ⟪x,value A (reading l g)⟫_ℂ = 0)
    (u : Test 2 n) : ⟪x,joint hr ha hw l u⟫_ℂ = 0 := by
  obtain ⟨V,hv,hz⟩ := separate_patch ((innerSL ℂ x).comp (joint hr ha hw l)) hd (by
    intro g hg
    have he : productTest g = SchwartzMap.productTensor (JointField.complexify ∘ g) := by
      refine SchwartzMap.ext fun z => ?_
      rw [productTest_apply,Complex.ofReal_prod,SchwartzMap.productTensor_apply]
      rfl
    have hx := h g hg
    rw [reading,value,letters,List.map_ofFn] at hx
    rw [he,ContinuousLinearMap.comp_apply,joint_product]
    exact hx)
  exact Projection.Reeh.spectral_zero hW (Projection.Reeh.joint l hr ha hw).choose_spec.2 x hv hz u

include hr ha hw hW in
theorem patch_eq (B C : E →L[ℂ] H)
    (h : ∀ m, ∃ (D : Fin m → Set (Point 2)) (y : Config 2 m), (∀ i, D i ∈ 𝓝 (y i)) ∧
      ∀ (l : Fin m → Fin 2) (g : Fin m → RealTest), (∀ i, Inside (D i) (g i)) →
        B (value A (reading l g)) = C (value A (reading l g))) (x : E) : B x = C x := by
  refine (joint_total hr ha hw).induction (P := fun x => B x = C x)
    (isClosed_eq B.continuous C.continuous) (fun u => ?_) (by simp)
    (fun _ _ h₁ h₂ => by rw [map_add,map_add,h₁,h₂]) (fun c x hx => by rw [map_smul,map_smul,hx]) x
  obtain ⟨D,y,hd,he⟩ := h u.1
  apply ext_inner_left ℂ
  intro z
  rw [← sub_eq_zero,← inner_sub_right,← _root_.sub_apply,
    ← ContinuousLinearMap.adjoint_inner_left]
  refine joint_zero hr ha hw hW u.2.1 _ hd (fun g hg => ?_) u.2.2
  rw [ContinuousLinearMap.adjoint_inner_left,_root_.sub_apply,he _ g hg,
    sub_self,inner_zero_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Path
