module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Split

/-! The deletion sum is evaluated on one fixed full experiment.
Only the estimates of its nonempty deletions will use compressed
records and the location of a missing index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross

open Reference Reference.LocalTest Critical
open Meet.Reading
open Meet.Reading.Orbit hiding weight
open Meet.Reading.Orbit renaming weight → stageWeight
open Insertion (Supported Moderate Small moment moment_nonneg)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MeasureTheory Filter Finset
open Magnetic.Word.Density (cylinder space)
open scoped Classical RealInnerProductSpace Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ}
    {Q : FieldLaw 2} {Δ : ℝ} {v : Letter.Packet.Field.Model Q Δ m A}
    {L : Module.Dual ℝ (regular v.fixed)}
open Moment (size size_nonneg)
open Insertion (crop crop_supported)


open Reference.Action.Series
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Setup)
open Magnetic.Word.Density (weight_nonneg weight_mul)


open Insertion (Close)
open Insertion.Variation (local_size)

open Module MvPowerSeries
open Profile (Realizes scalar)
open Letter.Center (reading)
open Letter.Period (StationaryCoordinates)
open UniqueCFT.Rigidity.Arc (Jet QuotientRing read_box complexSeries)
open WordJet (Direction testNorm)
variable {r : ℕ} {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {ρ : MvPowerSeries (Fin r) ℝ →+* Direction} {φ : Terminal.Arc (Fin r)}
    {M : ℕ}

local notation "R" => MvPowerSeries (Fin r) ℝ


variable (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    (hk : ∀ i, ∀ j ≤ M, PowerSeries.coeff j (φ (complexSeries _ (a.drift i))) = 0)

open Exterior (piece link retained multiplier piece_mul all_retained)
open WordJet.Shield (weight)
variable {I : Type} [Fintype I]

variable {Ω B : Type} [Fintype Ω]
    (q : Ω → ℝ) (b : Ω → B) (m₀ H : Ω → ℝ)
    (D : ℕ) (u : Ω → Exterior.sheet D A) (t : Site → Option I)

include hr ha in
theorem restore {k : ℕ} (hk : k < Fintype.card I)
    {X : ℝ} (hx : 0 ≤ X)
    (h : ∀ S : Finset I, ∀ i ∉ S,
      |PowerSeries.coeff k (determinant q b (retained a ρ D (kept D t S) ∘ u) m₀ H)| ≤ X) :
    |PowerSeries.coeff k (determinant q b (multiplier a ρ D ∘ u) m₀ H)| ≤
      2^Fintype.card I * X := by
  have he : WordJet.Shield.weight univ (fun i => part a ρ D t i ∘ u)
      (retained a ρ D (fiber D t none) ∘ u) ∅ = multiplier a ρ D ∘ u := by
    rw [retained_weight,sdiff_empty,complete,all_retained]
  rw [← he,← card_univ]
  refine bound q b _ m₀ H (E := fun i => part a ρ D t i ∘ u) (by simpa only [card_univ] using hk)
    (fun i _ _ => part_zero hr ha D t i _) hx ?_
  intro J _ hJ
  obtain ⟨i,hi⟩ := hJ
  rw [retained_weight]
  exact h _ i fun h' => (mem_sdiff.mp h').2 hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross
end
