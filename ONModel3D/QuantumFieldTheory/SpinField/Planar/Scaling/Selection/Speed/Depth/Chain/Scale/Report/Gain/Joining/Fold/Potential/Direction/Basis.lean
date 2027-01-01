module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Solver
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Grade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Spatial

/-! Choose the finitely many physical directions once and extend their columns linearly to the whole direction space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology


open Critical
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Joining.Passage (ComparisonData)
open Selection.Letter.Packet.Field (Model)
open Actual.Bridge (TracedAdmits TracedData level)

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m L : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {ν : ProbabilityMeasure Ω}
    {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Layers A}
    {R S a : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Center (corrected)
variable {I : Type} [Fintype I] {p : Profile v g w Z D hκ r f S χ}
    {B : OrthonormalBasis I ℝ X}


structure Directions (p : Profile v g w Z D hκ r f S χ) (B : OrthonormalBasis I ℝ X) where
  V : I → Fields X p.q
  T : I → Laws A X S
  solved : ∀ j, p.Holds (B j) (V j) (T j)

theorem Profile.directions [g.NeBot] [FiniteDimensional ℝ X]
    (p : Profile v g w Z D hκ r f S χ) (B : OrthonormalBasis I ℝ X) :
    Nonempty (Directions p B) := by
  choose V T h using fun j => p.solve (B j) (B.orthonormal.norm_eq_one j).le
  exact ⟨V,T,h⟩

namespace Directions

variable (a : Directions p B)

def field (s : ℕ) (x : X) (n i : ℕ) : X →ₗ[ℝ] Hilbert (p.q s i) :=
  B.toBasis.constr ℝ (fun j => corrected hκ p.lower p.F (a.V j) s x n i)

def row (s : ℕ) (x : X) (n i : ℕ) : X →ₗ[ℝ] Reverse.Row A (S s) :=
  B.toBasis.constr ℝ (fun j => a.T j s x n i)

theorem field_basis (s : ℕ) (x : X) (n i : ℕ) (j : I) :
    a.field s x n i (B j) = corrected hκ p.lower p.F (a.V j) s x n i :=
  B.toBasis.constr_basis ℝ _ j

theorem row_basis (s : ℕ) (x : X) (n i : ℕ) (j : I) :
    a.row s x n i (B j) = a.T j s x n i :=
  B.toBasis.constr_basis ℝ _ j

theorem field_apply (s : ℕ) (x : X) (n i : ℕ) (ξ : X) :
    a.field s x n i ξ = ∑ j, ⟪B j,ξ⟫ • corrected hκ p.lower p.F (a.V j) s x n i := by
  simp only [field,Module.Basis.constr_apply_fintype,Module.Basis.equivFun_apply,
    OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply]

theorem row_apply (s : ℕ) (x : X) (n i : ℕ) (ξ : X) :
    a.row s x n i ξ = ∑ j, ⟪B j,ξ⟫ • a.T j s x n i := by
  simp only [row,Module.Basis.constr_apply_fintype,Module.Basis.equivFun_apply,
    OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply]

end Directions

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
