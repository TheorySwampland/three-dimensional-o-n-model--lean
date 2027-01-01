module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Rank.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Residue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Isomorphism

/-! Express the constant solution as an actual continuous linear equivalence on detector coordinates. -/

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

open Flow.Joint.Change (array realArray solution solution_residue)
open Letter.Period
open Letter.Period.Magnetic.Germ (sample_zero)

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {G : F.Solvable ι N r o V} (d : G.PeriodData) (w : Neutral s)

local notation "σ₀" => Separated.residue (M := M) a.experiment.zero
local notation "π₀" => Separated.project a.drift M

def Spans (G : F.Solvable ι N r o V) (d : G.PeriodData) : Prop :=
  ∃ L : (Fin r → ℝ) ≃L[ℝ] (Fin r → ℝ), ∀ y i,
    ∑ c, G.fold (i,c) * (bank M u ρ F *ᵥ embedding M u ρ w *ᵥ y) c =
      d.column (L y) i

theorem spans {P : (κ → ℝ) →L[ℝ] ι → ℝ} (hP : G.fold = Flow.Frame.array P)
    {x : (Fin r → ℝ) → Table.Map F.Tone} {η : Flow.Wide}
    (hx : x 0 = F.slice o η.width)
    (h : ∃ W : Matrix (Fin r) (Fin r) ℝ, IsUnit W ∧
      (realArray a.drift M P).map σ₀ * (bank M u ρ F * embedding M u ρ w) =
        (array a.drift M (solution G η ∘ x)).map σ₀ * W) :
    Spans M u w G d := by
  obtain ⟨W,hW,he⟩ := h
  let A : (Fin r → ℝ) →L[ℝ] Fin r → ℝ := W.mulVecLin.toContinuousLinearMap
  have hi : Function.Injective A := Matrix.mulVec_injective_iff_isUnit.mpr hW
  have hs : Function.Surjective A := Matrix.mulVec_surjective_iff_isUnit.mpr hW
  let L := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  have h₀ (i : ι) (j : κ) : (realArray a.drift M P).map σ₀ i j = G.fold (i,j) := by
    rw [hP,Matrix.map_apply,realArray,array,Matrix.of_apply,sample_zero]
    rfl
  rw [solution_residue a.drift M d hx] at he
  refine ⟨L,fun y i => ?_⟩
  have hh := congrArg (fun T => T *ᵥ y) he
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at hh
  have hL : L.toContinuousLinearMap = A := ContinuousLinearEquiv.coe_ofBijective A _ _
  have heq : L y = W *ᵥ y := congrArg (fun f => f y) hL
  rw [Flow.apply_eq_sum,heq]
  simpa only [Matrix.mulVec,dotProduct,h₀,Matrix.of_apply] using congrFun hh i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin.Rank
end
