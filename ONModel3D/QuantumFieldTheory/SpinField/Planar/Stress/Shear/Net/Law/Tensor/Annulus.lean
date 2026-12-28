module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Annulus.Result

/-! Taking the lattice limit first allows any fixed admissible angular
schedule. One, two and three report positions use the same local
estimate, the same marked grid and the same normalization. -/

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
    {W : Grid.Window} {k : ℕ} {d a D : ℝ}

theorem tensor_of_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ) (ht : Current.BoundedTwist)
    (hk : 4 ≤ (k:ℝ)) (ha : 0 < a) (hD : 1 ≤ D)
    (hu : Root.Block.Uniform ν W k d a D) :
    let B := sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1)
    0 < B ∧ IsConformalStressTensor μ K Δ B (Multiple.kernel ν z Δ B)
      (magneticInsertion K Δ B) := by
  obtain ⟨α,hα,hα',hr⟩ := Rotation.planeBound hν hS h
  have hp : Parameters α (1/8) := ⟨hα,hα'.le,by norm_num,by norm_num⟩
  have hA : (1:ℝ) < 2 := one_lt_two
  have hb := Response.Root.coarse_of_uniform hν hS h hk hp hA (by norm_num)
    (Rotation.control hν hS h) hr ha (zero_lt_one.trans_le hD) hu
  exact tensor_of_reports hν hS h ht hk ha hD hu.sector hA hb

theorem tensor_of_block (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ) (ht : Current.BoundedTwist) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ {k : ℕ} {W : Grid.Window} {d m : ℝ},
      4 ≤ (k:ℝ) → 0 < d → d ≤ m → 20 ≤ m → Root.Block.LocalEstimate ν k W d m ξ →
      let B := sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1)
      0 < B ∧ IsConformalStressTensor μ K Δ B (Multiple.kernel ν z Δ B)
        (magneticInsertion K Δ B) := by
  obtain ⟨ξ,hξ,hu⟩ := Root.Block.uniform hν ht
  refine ⟨ξ,hξ,?_⟩
  intro k W d m hk hd hl hm he
  obtain ⟨_,_,ha,hD,hU,_⟩ := hu hd hl hm he
  exact tensor_of_uniform hν hS h ht hk ha hD hU

/-- Once the block estimate is available for all fine grids, one
fixed grid suffices. The limiting tensor retains no grid parameter. -/
theorem tensor_of_standard (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ) (ht : Current.BoundedTwist)
    (he : ∀ ξ : ℝ, 0 < ξ → ∃ m d : ℝ, 100 ≤ m ∧ 0 < d ∧ d ≤ m ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k:ℝ),
      Root.Block.LocalEstimate ν k (Grid.Window.standard k hk) d m ξ) :
    let B := sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1)
    0 < B ∧ IsConformalStressTensor μ K Δ B (Multiple.kernel ν z Δ B)
      (magneticInsertion K Δ B) := by
  obtain ⟨ξ,hξ,hu⟩ := tensor_of_block hν hS h ht
  obtain ⟨m,d,hm,hd,hl,hk⟩ := he ξ hξ
  obtain ⟨k,hk,hk'⟩ := (hk.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (4:ℝ))).exists
  exact hu hk' hd hl (by linarith) (hk hk')

/-- A single admissible dose estimate at each prescribed tolerance.
All remaining microscopic and continuum scales can then be chosen
after the local grid has been fixed. -/
def SmallDose (ν : Grid.Law) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (W : Grid.Window) (d m : ℝ) (n : ℕ) (C : ENNReal),
    4 ≤ (k:ℝ) ∧ 0 < d ∧ d ≤ m ∧ 20 ≤ m ∧ Root.Block.LocalDose ν k W d m n C ∧
      Height.Minimum.price (Root.Block.scaleRadius m d) ^ n * (2 * C) ≤ ENNReal.ofReal ε

theorem tensor_of_smallDose (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ) (ht : Current.BoundedTwist)
    (hs : SmallDose ν) :
    let B := sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1)
    0 < B ∧ IsConformalStressTensor μ K Δ B (Multiple.kernel ν z Δ B)
      (magneticInsertion K Δ B) := by
  obtain ⟨ξ,hξ,hu⟩ := tensor_of_block hν hS h ht
  obtain ⟨k,W,d,m,n,C,hk,hd,hl,hm,he,hc⟩ := hs (ξ^2) (sq_pos_of_pos hξ)
  exact hu hk hd hl hm (he.localEstimate (by linarith) hd hξ.le hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
