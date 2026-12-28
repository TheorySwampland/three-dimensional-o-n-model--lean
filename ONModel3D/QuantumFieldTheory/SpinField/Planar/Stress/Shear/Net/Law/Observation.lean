module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Bound

/-! The two external magnetic probes detect strictly positive shear.
The finite-grid comparison and the response estimate refer to the
same lattice law, normalization and continuum field. -/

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

/-- The complete Taylor expansion uses only the coarse response tail. -/
theorem shear_positive (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ)
    (hk : 4 ≤ (k:ℝ)) (ha : 0 < a) (hD : 1 ≤ D)
    (hsec : Root.Nets.SectorBound ν W k d a D p) (hA : 1 < A)
    (ht : Response.Root.CoarseTail ν z W (Grid.heights k d) k A) :
    0 < sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1) := by
  obtain ⟨c,m,hc,hp,_,hd⟩ := Limit.exists_comparison hν hS h
  have hk' : 1 ≤ (k:ℝ) := by linarith
  exact Full.shear_positive hν hS h hp hc.indices hk hA ht
    (hd W k hk' hk ha hD hsec)

/-- If the affine approximation is already known, the leading term
alone gives the same result. -/
theorem shear_positive_of_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ)
    (hk : 4 ≤ (k:ℝ)) (ha : 0 < a) (hD : 1 ≤ D)
    (hsec : Root.Nets.SectorBound ν W k d a D p) (hA : 0 ≤ A)
    (hr : Response.Coarse.Bound ν z μ (Grid.Net.reading W ν (Grid.heights k d) k) A) :
    0 < sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1) := by
  obtain ⟨c,m,hc,_,hp,hd⟩ := Limit.exists_comparison hν hS h
  have hk' : 1 ≤ (k:ℝ) := by linarith
  exact Passage.shear_positive hν hS h hp hc.indices hk hA hr
    (hd W k hk' hk ha hD hsec)

/-- A positive and finite limit for the normalized four-point quantity. -/
theorem shear_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ)
    (hk : 4 ≤ (k:ℝ)) (ha : 0 < a) (hD : 1 ≤ D)
    (hsec : Root.Nets.SectorBound ν W k d a D p) (hA : 1 < A)
    (ht : Response.Root.CoarseTail ν z W (Grid.heights k d) k A) :
    ∃ B : ℝ, 0 < B ∧ Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B) :=
  ⟨_,shear_positive hν hS h hk ha hD hsec hA ht,Shear.square_tendsto hν hS h⟩

/-- A fixed smallness threshold in the local report test suffices for
all sufficiently wide nets with the given response estimate. -/
theorem shear_of_local (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ) (ht : Current.BoundedTwist) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ {k : ℕ} {W : Grid.Window} {d m A : ℝ},
      4 ≤ (k:ℝ) → 0 < d → d ≤ m → 20 ≤ m → Root.Block.LocalEstimate ν k W d m ξ →
      1 < A → Response.Root.CoarseTail ν z W (Grid.heights k d) k A →
      0 < sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1) := by
  obtain ⟨ξ,hξ,hu⟩ := Root.Block.uniform hν ht
  refine ⟨ξ,hξ,?_⟩
  intro k W d m A hk hd hl hm he hA hr
  obtain ⟨_,_,ha,hD,_,hsec⟩ := hu hd hl hm he
  exact shear_positive hν hS h hk ha hD hsec hA hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
