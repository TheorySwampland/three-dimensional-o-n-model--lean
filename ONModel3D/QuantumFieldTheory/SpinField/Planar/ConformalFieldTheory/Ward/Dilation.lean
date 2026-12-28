module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Wick
public import UniqueCFT.Field.GNS.DilationTube
import UniqueCFT.Field.SimilarityDilation
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanTubeIdentity

/-! Dilations of a separated Euclidean kernel determine dilations of the
entire Wightman distribution, including tests meeting diagonals. We use
uniqueness on the ordered Wick section before taking boundary values. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward

open Critical Critical.Interaction Scaling.FirstZero.Ball Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.WickRotationReconstruction QFTInfra.WightmanAxiom
open UniqueCFT.Tube (ordered_injective ordered_nonempty wickLinear)
open UniqueCFT.GNS (scaleKernel jointDilation)

variable {M : MomentFamily 2} {K : Kernel 2} {Δ r : ℝ} {W : JointDistribution 2 (Fin 2)}
    {n : ℕ} {l : Fin n → Fin 2} {F : ComplexConfig 2 n → ℂ}

theorem scale_kernel (hk : RepresentsSeparated M K) (hs : Similar K Δ)
    (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    (hw : ∀ t : ZeroTest 2 n, M n l t.val = ∫ y, F (wickRotate y) * t.val y)
    (hr : 0 < r) : ∀ z ∈ forwardTube 2 n, scaleKernel Δ r F z = F z := by
  have ha := ordered_slice hk hF hw
  have hb := UniqueCFT.GNS.differentiableOn_scaleKernel (Δ := Δ) hr hF
  rw [IsingI.forwardTube_eq] at hb hF ⊢
  refine forwardTube_eq_of_eq_on_wickRealSection _ _ hb hF fun x hx => ?_
  have hx₀ : x ∈ orderedPositiveTimeRegion 2 n :=
    mem_orderedPositiveTimeRegion_of_wickRotate_mem_forwardTube hx
  have hx₁ : r⁻¹ • x ∈ orderedPositiveTimeRegion 2 n := fun i =>
    ⟨mul_pos (inv_pos.mpr hr) (hx₀ i).1, fun j hij =>
      mul_lt_mul_of_pos_left ((hx₀ i).2 j hij) (inv_pos.mpr hr)⟩
  have hd : K n l (r⁻¹ • x) = (r⁻¹) ^ (-(n : ℝ) * Δ) * K n l x := by
    simpa only [Matrix.one_mulVec, add_zero] using!
      hs n l x (ordered_injective hx₀) 1 0 r⁻¹ (by simp) (inv_pos.mpr hr)
  have he : wickRotate (r⁻¹ • x) = r⁻¹ • wickRotate x := (wickLinear n).map_smul _ x
  have h₀ : F (wickRotate x) = (K n l x : ℂ) := ha hx₀
  have h₁ : F (wickRotate (r⁻¹ • x)) = (K n l (r⁻¹ • x) : ℂ) := ha hx₁
  change scaleKernel Δ r F (wickRotate x) = F (wickRotate x)
  rw [scaleKernel, UniqueCFT.GNS.jointWeight, ← Complex.ofReal_inv, UniqueCFT.dilation_weight hr Δ n,
    Complex.ofReal_mul, mul_inv_cancel_right₀ (Complex.ofReal_ne_zero.mpr (pow_pos hr _).ne'),
    ← he, h₀, h₁, hd, Real.inv_rpow hr.le, Complex.ofReal_mul, Complex.ofReal_inv,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr _).ne')]

/-- Scaling on the whole real-time test space follows from a single joint Wick pair. -/
theorem wightman_dilation (hw : IsJointWickPair M W) (hk : RepresentsSeparated M K)
    (hs : Similar K Δ) (l : Fin n → Fin 2) (hr : 0 < r) (t : Test 2 n) :
    UniqueCFT.GNS.jointWeight Δ r n * W n l (jointDilation n r hr t) = W n l t := by
  obtain ⟨F, hF, _, hb, he⟩ := hw n l
  have hd := scale_kernel hk hs hF (fun t => (he t).2) hr
  obtain ⟨x, hx⟩ := ordered_nonempty n
  let η : Config 2 n := fun i j => (wickRotate x i j).im
  have hη : ForwardDirection η := IsingI.wickRotate_mem_forwardTube hx
  refine tendsto_nhds_unique_of_eventuallyEq
    (UniqueCFT.GNS.boundary_scaleKernel (Δ := Δ) hr hb t η hη) (hb t η hη) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact integral_congr_ae (Eventually.of_forall fun y =>
    congrArg (· * t y) (hd _ (IsingI.approach_mem_forwardTube hη hε y)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward
