module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Wick
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Bump
public import UniqueCFT.Conformal.Tube.RealBoundary
import UniqueCFT.Conformal.DistributionProduct

/-! Transport one real-time Ward identity through the forward tube of the
same ordered Wightman distribution. The tests on the boundary are compact
real tensors. The conclusion concerns the Euclidean component density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.Foundation.Tube
open QFTInfra.WightmanAxiom
open Critical.Rotation (productTest productTest_apply)
open UniqueCFT.Tube (Boundary residual transpose transpose_product exists_variation)
open UniqueCFT.Diamond (realTimeVariation)

variable {n : ℕ} {Δ : ℝ} {w : Test 2 n →L[ℂ] ℂ}
    {N : ℕ+} {M : MomentFamily N} {K : Kernel N} {W : JointDistribution 2 (Fin N)}

/-- One ordered real-time distribution tested with the special conformal
generator. The component labels are fixed in w before any variation. -/
def RealTime (Δ : ℝ) (w : Test 2 n →L[ℂ] ℂ) : Prop :=
  ∀ f : Fin n → RealTest, (∀ i, HasCompactSupport ⇑(f i)) →
    ∀ g : Fin n → RealTest, (∀ i x, g i x = realTimeVariation Δ (f i) x) →
      ∑ i, w (productTest (Function.update f i (g i))) = 0

private theorem tensor (f : Fin n → RealTest) (x : Config 2 n) :
    productTest f x = ∏ i, (f i (x i) : ℂ) := by
  rw [productTest_apply, Complex.ofReal_prod]

private theorem compact_tensor {f : Fin n → RealTest} (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    HasCompactSupport ⇑(productTest f) := by
  rw [show ⇑(productTest f) = Complex.ofReal ∘ UniqueCFT.wardProduct f from
    funext (productTest_apply f)]
  exact (UniqueCFT.hasCompactSupport_wardProduct hf).comp_left Complex.ofReal_zero

theorem RealTime.transpose_sum (h : RealTime Δ w) (f : Fin n → RealTest)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) : ∑ i, w (transpose Δ i (productTest f)) = 0 := by
  choose g hg using fun i => exists_variation Δ (f i) (hf i)
  refine Eq.trans ?_ (h f hf g hg)
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg w (SchwartzMap.ext fun x =>
    (transpose_product Δ (tensor f) i (hg i) x).trans (tensor _ x).symm)

/-- The real compact tensors determine the holomorphic residual. -/
theorem RealTime.tube (h : RealTime Δ w) {F : ComplexConfig 2 n → ℂ}
    (hF : DifferentiableOn ℂ F (forwardTube 2 n)) (hb : HasBoundaryValue F w) :
    ∀ z ∈ forwardTube 2 n, residual Δ F z = 0 := by
  have hB : Boundary F w.toLinearMap := ⟨hF, fun f _ => hb f⟩
  have hD := hB.residual Δ
  apply UniqueCFT.Tube.zero_of_real_tensors hD.holo
  intro f hf η hη
  have ht := hD.limit (productTest f) (compact_tensor hf) η hη
  have he : ∑ i, w.toLinearMap (transpose Δ i (productTest f)) = 0 :=
    h.transpose_sum f hf
  rw [he] at ht
  simpa only [tensor] using! ht

theorem RealTime.germ {l : Fin n → Fin N} (h : RealTime Δ (W n l))
    (hw : IsJointWickPair M W) (hk : RepresentsSeparated M K) : Germ Δ (K n l) := by
  obtain ⟨F, hF, _, hb, he⟩ := hw n l
  exact germ_of_tube hk hF (fun t => (he t).2) (h.tube hF hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward
end
