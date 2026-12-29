module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Wedge.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Wightman
public import UniqueCFT.Field.Spectrum.Gram
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh.Spectrum
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tensor
import UniqueCFT.Field.Ordered.WedgePatch

/-! For each ordered list of magnetic labels, spectral uniqueness
extends the vanishing on a single wedge product patch to all tests. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical Critical.Vacuum Metric QFTInfra.Foundation QFTInfra.WightmanAxiom Submodule
open UniqueCFT.GNS (WedgeWord)
open UniqueCFT.GNS.Spectrum.Wick (Total)
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}

theorem wedge_total (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i)
    (hw : A.Represents W) (hW : IsWightmanMultiplet W) :
    Total (fun u : Σ n, (Fin n → Fin 2) × WedgeWord n => wedgeVector A u.2.1 u.2.2) := by
  let L := Submodule.span ℂ (Set.range (fun u : Σ n, (Fin n → Fin 2) × WedgeWord n =>
    wedgeVector A u.2.1 u.2.2))
  let V := L.topologicalClosure
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  change V = ⊤
  apply orthogonal_eq_bot_iff.mp
  refine eq_bot_iff.mpr fun v hv => ?_
  have hword (w : Word 2 (Fin 2)) : ⟪v, A.vector w⟫_ℂ = 0 := by
    obtain ⟨J, hJ, hgram⟩ := Projection.Reeh.joint (labels w) hr had hw
    obtain ⟨u, x, hx⟩ := WedgeWord.exists_patch w.length
    have hcut (ψ : Test 2 w.length) : J (u.cut ψ) ∈ V := by
      let F := J.comp u.cut
      let K := V.comap F.toLinearMap
      have hc : IsClosed (K : Set (Test 2 w.length)) :=
        L.isClosed_topologicalClosure.preimage F.continuous
      change ψ ∈ K
      refine hc.closure_subset_iff.mpr ?_ (jointTensorDensity w.length ψ)
      apply Submodule.span_le.mpr
      rintro φ ⟨f, hf⟩
      change J (u.cut φ) ∈ V
      rw [u.cut_tensor f φ hf]
      have he : J (u.multiply f).product = wedgeVector A (labels w) (u.multiply f) := by
        exact hJ _
      rw [he]
      exact L.le_topologicalClosure (Submodule.subset_span ⟨⟨w.length, labels w, u.multiply f⟩, rfl⟩)
    have hzero := Projection.Reeh.spectral_zero hW hgram v
      (ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)) (fun ψ hψ => by
        have he : u.cut ψ = ψ := by
          apply SchwartzMap.ext
          intro y
          rw [u.cut_apply]
          by_cases hy : ψ y = 0
          · rw [hy, mul_zero]
          · rw [hx y (hψ (subset_tsupport _ hy)), one_mul]
        have hm := hcut ψ
        rw [he] at hm
        exact (mem_orthogonal' _ _).mp hv _ hm) (SchwartzMap.productTensor (tests w))
    rw [hJ] at hzero
    change ⟪v, A.vector (make (labels w) (tests w))⟫_ℂ = 0 at hzero
    rwa [make_labels_tests] at hzero
  have hzero (y : E) : ⟪v, y⟫_ℂ = 0 :=
    (show Total A.vector from hr.cyclic).induction
      (P := fun y => ⟪v, y⟫_ℂ = 0)
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
      hword (inner_zero_right _)
      (fun _ _ ha hb => by rw [inner_add_right, ha, hb, zero_add])
      (fun _ _ ha => by rw [inner_smul_right, ha, mul_zero]) y
  rw [Submodule.mem_bot]
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp (hzero v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
