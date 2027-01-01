module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Baseline
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Exponent
import Mathlib.Tactic.Linarith

/-! The measured analytic availability needed at every requested dilation height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short (units locations)
open Letter.Period.Separated (residue residue_project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open MvPowerSeries Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {u : Short.Free.Fields a α}
    {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : Wide}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "β" => (width m:ℝ)

open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Eliminate (low Label)

namespace Survey

variable (y : Survey u o η)
    {σ : Type} [Fintype σ] {g : σ → (Fin r → ℝ) → ℝ}
    {I : Type*} {l : Filter I} {z : I → (Fin r → ℝ)} {P : I → FieldLaw 2}
    {T ι : Type} [Fintype T] [Fintype ι] [MeasurableSpace T] [DiscreteMeasurableSpace T]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {q L h k v₀ : ℝ} [FiniteDimensional ℝ (low Q Δ q)] {j B : ℕ}
    {sp : Spectrum Q Δ} {e : OrthonormalBasis T ℝ (low Q Δ q)}
    {f : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal q)}
    {d : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {c₀ : T → Label h k →₀ ℝ} {d₀ : T → Mobius.Table.Outside →₀ ℝ}
    (t : Template sp e f d h k L B j c₀ d₀ v₀)

open NonGaussian MeasureTheory
open Equator.Rigid (Measured)
open Mobius.Table (Outside)

def Available (u : Short.Free.Fields a α) (t : Template sp e f d h k L B j c₀ d₀ v₀) : Prop :=
  ∃ (θ : Wide) (Y : Family → R) (D : Module.End R (T → R)), θ.val ≤ 1/10 ∧
    (∀ v, Mark.gram t.frame u.form (D v) = v) ∧ t.book.Printed u.form D t.frame Y ∧
    t.gain.Extends a.drift Y θ

def Admits (u : Short.Free.Fields a α)
    (d : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3))
    (h k L : ℝ) (B : ℕ) : Prop :=
  ∀ (c : ℝ), 3 ≤ c → ∀ q : ℝ, c < q → ∀ [FiniteDimensional ℝ (low Q Δ q)]
    (n l : ℕ) (e : OrthonormalBasis (Fin n) ℝ (low Q Δ q))
    (f : OrthonormalBasis (Fin l) ℝ (sector sp.system sp.orthogonal q))
    (x : Fin n → Label h k →₀ ℝ), ∀ᶠ j : ℕ in atTop,
    ∀ (w : Fin n → Outside →₀ ℝ)
      (p : Template sp e f d h k L B j x w (((B:ℝ)^j)^c / ((B:ℝ)^j)^3)),
      p.spacious → Available u p

end Survey

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
