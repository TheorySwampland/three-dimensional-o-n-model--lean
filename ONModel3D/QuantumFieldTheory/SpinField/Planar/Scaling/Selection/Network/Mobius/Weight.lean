module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Weigh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Weight

/-! The weight condition for the complete magnetic table of one conformal
cluster law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter
open Equator.Rigid (normalizedKernel Measured)
open Eliminate (realize low)
open ContinuousLinearMap (adjoint)
open Diagram (Graph)

namespace Table

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ} {κ : Type} [Fintype κ]

/-- The finite tables of the elimination at one cluster law. -/
def kit [FiniteDimensional ℝ (low Q Δ 44)] (e : OrthonormalBasis κ ℝ (low Q Δ 44))
    (c : κ → Inside →₀ ℝ) (d : κ → Outside →₀ ℝ) : Kit κ :=
  ⟨gate e c d,fun i => tab (c i),fun j => tab (d j)⟩

/-- The complete magnetic table of a conformal cluster law satisfies the
weight condition. The inner tables are fixed before the scale. There is
no condition on the other physical charges. -/
theorem weights (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hw : Measured ν F p) (hQ : Q ∈ clusterLaws ν F p)
    (sys : Letter.Packet.Field.Radial.System Q Δ) [FiniteDimensional ℝ (low Q Δ 44)]
    (e : OrthonormalBasis κ ℝ (low Q Δ 44)) :
    ∃ c : κ → Inside →₀ ℝ, ‖realize e c Q Δ‖ ≤ 2 ∧ ∀ᶠ B : ℕ in atTop,
      ∃ d : κ → Outside →₀ ℝ,
        ‖(adjoint (realize e d Q Δ)).comp (realize e c Q Δ) - 1‖ ≤ 1/4 ∧
        ∃ C₀ : ℝ, 0 < C₀ ∧ Diagram.Weight.Bound C₀ (fun ω : Graph 4096 B =>
          diagram (normalizedKernel Q) Δ (kit e c d) B ω.2.val) := by
  obtain ⟨c,A₀,hA₀,hc,h⟩ := remove e hν hS hp hw hQ sys
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_gt_atTop (4096^2)] with B ⟨d,hd,hk⟩ hB
  obtain ⟨C₀,hC₀,hb⟩ := diagram_bound (k := kit e c d) hν hS hp hw hQ sys hA₀ le_rfl
    (by exact_mod_cast hB) (fun hX hM => hk hX hM)
  exact ⟨d,hd,C₀,hC₀,fun ω => hb ω.1 ω.2.val ω.2.property⟩

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
