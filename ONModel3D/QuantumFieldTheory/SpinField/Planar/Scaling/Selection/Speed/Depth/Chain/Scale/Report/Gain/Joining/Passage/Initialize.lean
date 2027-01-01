module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Shared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Scale
import Mathlib.Tactic.NormNum

/-! A fixed physical channel gives a nontrivial visiting filter
at each offset, and the chosen floor applies to every schedule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Filter MeasureTheory Reference Critical NonGaussian
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (Aligned)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Joining.Passage (Sampling ComparisonData)
open Recovery.Letter (Word)
open Selection.Letter.Packet.Field (Model)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A} (s : Stationary v)
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {l : Filter ℕ}
    {r : Route A (Word A m)} {w : ℕ → ℝ} {ε δ κ : ℝ} {y : ℕ → Letters A}

theorem nontrivial_axis (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (v : Model Q Δ m A) (L : ℕ) :
    (axis ν S p Q m L).NeBot := by
  have hm : 0 < m := by
    have hw := v.wide
    by_contra! hh
    have hz := Nat.eq_zero_of_le_zero hh
    subst m
    norm_num [Stress.Fixed.Construction.Mesh.Root.Block.width] at hw
  exact fixed_recurrent hν hS hp hQ (Meet.Restart.scales v.system.covariance) (log_width hm) _

theorem registered_axis (h : Aligned ν v r l y s.coordinates.detector ε δ)
    (ht : Sampling v.K v.q l w κ y) {b₀ : ℝ} (hb₀ : 0 < b₀) :
      (∃ L₀ : ℕ, Nonempty (Radial.Magnetic.Actual.Physical.System ν v l y
        s.coordinates.detector ε L₀)) ∧
      ∃ (F : ℕ → ∀ j, Word A j → ℝ) (b : ℝ) (hb : 0 < b), b ≤ b₀ ∧
      Sampling v.K v.q l w b y ∧
        ∀ μ : Schedule, ComparisonData ν v.interior v.U.letter r v.q l y
          s.coordinates.detector ε δ hb μ w F := by
  obtain ⟨hw,hc⟩ := h
  have hsmall := ht.smaller (lt_min hb₀ ht.positive) (min_le_right _ _)
  obtain ⟨F,b,hb,hle,hs,hf⟩ := hc.shared v.interior hsmall
  exact ⟨hw,F,b,hb,hle.trans (min_le_left _ _),hs,hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
