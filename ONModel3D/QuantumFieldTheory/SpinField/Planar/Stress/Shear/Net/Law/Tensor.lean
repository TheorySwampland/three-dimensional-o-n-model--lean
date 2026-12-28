module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Continuum.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse

/-! The calibrated continuum field from the magnetic law. The shear
amplitude and all the kernels use the original fixed normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open NonGaussian
open Critical.Interaction (Kernel)
open QFTInfra.WightmanAxiom (JointDistribution)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {N : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {W : Grid.Window} {k : ℕ} {d a D p A : ℝ}

theorem tensor_of_reports (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ) (ht : Current.BoundedTwist)
    (hk : 4 ≤ (k:ℝ)) (ha : 0 < a) (hD : 1 ≤ D)
    (hsec : Root.Nets.SectorBound ν W k d a D p) (hA : 1 < A)
    (hr : Response.Root.CoarseTail ν z W (Grid.heights k d) k A) :
    let B := sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1)
    0 < B ∧ IsConformalStressTensor μ K Δ B (Multiple.kernel ν z Δ B)
      (magneticInsertion K Δ B) := by
  have hb := shear_positive hν hS h hk ha hD hsec hA hr
  exact ⟨hb,tensor_of_shear_limit hν hS h ht hb.ne' (Shear.square_tendsto hν hS h)⟩

theorem tensor_of_local (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ) (ht : Current.BoundedTwist) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ {k : ℕ} {W : Grid.Window} {d m A : ℝ},
      4 ≤ (k:ℝ) → 0 < d → d ≤ m → 20 ≤ m → Root.Block.LocalEstimate ν k W d m ξ →
      1 < A → Response.Root.CoarseTail ν z W (Grid.heights k d) k A →
      let B := sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1)
      0 < B ∧ IsConformalStressTensor μ K Δ B (Multiple.kernel ν z Δ B)
        (magneticInsertion K Δ B) := by
  obtain ⟨ξ,hξ,hu⟩ := shear_of_local hν hS h ht
  refine ⟨ξ,hξ,?_⟩
  intro k W d m A hk hd hl hm he hA hr
  have hb := hu hk hd hl hm he hA hr
  exact ⟨hb,tensor_of_shear_limit hν hS h ht hb.ne' (Shear.square_tendsto hν hS h)⟩

/-- The same threshold can be used when the local comparison is
supplied directly by the private height integrals. -/
theorem tensor_of_dose (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ) (ht : Current.BoundedTwist) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ {k : ℕ} {W : Grid.Window} {d m A : ℝ} {n : ℕ} {C : ENNReal},
      4 ≤ (k:ℝ) → 0 < d → d ≤ m → 20 ≤ m → Root.Block.LocalDose ν k W d m n C →
      Height.Minimum.price (Root.Block.scaleRadius m d) ^ n * (2 * C) ≤
        ENNReal.ofReal (ξ^2) →
      1 < A → Response.Root.CoarseTail ν z W (Grid.heights k d) k A →
      let B := sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1)
      0 < B ∧ IsConformalStressTensor μ K Δ B (Multiple.kernel ν z Δ B)
        (magneticInsertion K Δ B) := by
  obtain ⟨ξ,hξ,hu⟩ := tensor_of_local hν hS h ht
  refine ⟨ξ,hξ,?_⟩
  intro k W d m A n C hk hd hl hm he hc hA hr
  exact hu hk hd hl hm (he.localEstimate (by linarith) hd hξ.le hc) hA hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
