module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.L2
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main

/-!
# The two microscopic responses of a lattice net

The same choice of mesh realizes both polarizations. The resulting
tensor retains its local second moment, the cubic action and the exact
trace identity for the cell Ward argument.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh

open Critical Filter MeasureTheory Real
open scoped Topology
open NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Network}
    {A C K q H p ε γ c α κ : ℝ}

theorem MirrorBound.realization
    (hm : MirrorBound ν U (reportScale α κ) A C ε γ c H p)
    (hl : LocalBound ν U (reportScale α κ) A C K q)
    (hs : Parameters α κ)
    (hA : 0 ≤ A) (hC : 0 < C) (hK : 0 < K) (hq : 0 ≤ q)
    (hε : 0 < ε) (hγ : 1 < A * γ) (hc : 0 < c) (hH : 0 < H) (hp : 0 ≤ p)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) (hd : Shell.Detects ν) :
    let Q := physical U (reportScale α κ) A
    (∀ p, TrueResponse p (Response.projection Q p)) ∧
    CellMoment ν (reportScale α κ) Q ∧
    ∀ᶠ n in atTop, CubicTensor (Q n) ∧ ∀ σ, (Q n σ).trace = 0 := by
  have hh := reportScale_bound hs.alpha hs.kappa
  obtain ⟨F, hF, htr⟩ := hd.transfersL2 hν (predictionComparison ht) (by positivity : 0 ≤ 3 + ε)
  obtain ⟨G, hG, hg⟩ := hm.step hl hh hs.length hs.adjacent hA hC hK hq hε hγ hc hH hp hF htr
  refine ⟨fun P => ?_, hl.cellMoment hh hK hA hq, hl.symmetry⟩
  refine ⟨reportScale α κ, _, _, C, A, hh, hs.length, hC, hA, hl.projection P,
    hl.initial hh hC hK hA hs.length P, ε / 2, G, half_pos hε, hG, ?_⟩
  filter_upwards [hg, eventually_gt_atTop 0] with n hn hn' m hnm hmn
  rw [change_prediction _ _ _ _ hn']
  exact hn m hnm hmn P

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh
end
