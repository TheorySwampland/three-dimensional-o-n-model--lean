module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Rank.Capture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Real

/-! The scalar residue of the folded bank keeps the same invertible coordinate change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin.Rank

open Critical Reference
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates Neutral)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Magnetic.Short.Cubic
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open Network
open Network.Flow.Mark (panel gram Chain)
open scoped Classical Topology Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    (M : ℕ) {α : ℝ} (u : Fields a α)

local notation "ρ" => residue a.drift M a.experiment.zero
local notation "b" => (width m:ℝ)

variable {J : Type} [CommRing J] [Algebra ℝ J]
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J) (σ : J →ₐ[ℝ] ℝ)
    (hσ : ∀ y, σ (φ y) = residue a.drift M a.experiment.zero y)
    {κ ι : Type} [Fintype κ] [Fintype ι] {F : Flow.Frame κ}
    (w : Neutral s)

include hσ

omit [Fintype κ] in
theorem bank_residue (F : Flow.Frame κ) :
    (bank M u φ F).map σ = bank M u ρ F := by
  ext i j
  simp only [Matrix.map_apply,bank,Matrix.of_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,map_sum,map_mul,AlgHom.commutes,Algebra.algebraMap_self_apply,row,hσ]

theorem real {P : Matrix ι κ J} {Z : Matrix (Fin r) ι J} {U : Matrix ι (Fin r) J}
    (h : IsUnit (basis M u φ P Z w F) ∧ P * (bank M u φ F * embedding M u φ w) =
      U * basis M u φ P Z w F) :
    ∃ W : Matrix (Fin r) (Fin r) ℝ, IsUnit W ∧
      P.map σ * (bank M u ρ F * embedding M u ρ w) = U.map σ * W := by
  have he : (embedding M u φ w).map σ = embedding M u ρ w := by
    ext i j
    exact hσ _
  refine ⟨(basis M u φ P Z w F).map σ,h.1.map σ.toRingHom.mapMatrix,?_⟩
  have hv := congrArg (Matrix.map · σ) h.2
  rwa [Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,bank_residue M u φ σ hσ,he] at hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin.Rank
end
