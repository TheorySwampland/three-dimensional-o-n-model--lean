module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart.Along
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Base
import Mathlib.Tactic.Linarith

/-! Choose the earlier reader on this same family of fields without changing the physical source or its convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart

open Critical MeasureTheory Reference Filter Stress
open Letter.Packet.Field (Model)
open Critical.Interaction (Kernel)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Recovery.Letter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [TopologicalSpace (A × Tag.Bits)] [OpensMeasurableSpace (Site → A × Tag.Bits)]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m (A × Tag.Bits)}
    {I : Type} {l : Filter I} {P : I → FieldLaw 2} {d₁ : I → ℝ}
    {q₁ : I → Letters (A × Tag.Bits)} {U : Reader (A × Tag.Bits)}
    {F : I → Reference.Source} {T : I → Reference.Table (A × Tag.Bits)}

open Recovery.Letter.Restart.Symmetry (Group3)

variable {k : ℕ} {v₀ : Model Q Δ k (A × Tag.Bits)} {U₀ : Reader (A × Tag.Bits)}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)}

theorem Columns.previous (z : Columns l Q Δ v U P d₁ q₁ F T)
    (h : ∀ᶠ i in l, ∃ q t, Realization v₀.K U₀ (F i) t (P i) q ∧ Spectrum.Base β v₀.K q) :
    ∃ q t, Columns l Q Δ v₀ U₀ P d₁ q F t ∧ ∀ᶠ i in l, Spectrum.Base β v₀.K (q i) := by
  let P₀ (i : I) (a : Letters (A × Tag.Bits) × Reference.Table (A × Tag.Bits)) :=
    Realization v₀.K U₀ (F i) a.2 (P i) a.1 ∧ Spectrum.Base β v₀.K a.1
  have hs : ∀ i, ∃ a, (∃ b, P₀ i b) → P₀ i a := by
    intro i
    by_cases h₀ : ∃ b, P₀ i b
    · exact ⟨_,fun _ => h₀.choose_spec⟩
    exact ⟨(q₁ i,T i),fun hh => (h₀ hh).elim⟩
  choose a ha using hs
  have hp : ∀ᶠ i in l, P₀ i (a i) := by
    filter_upwards [h] with i hi
    obtain ⟨q,t,hb⟩ := hi
    exact ha i ⟨(q,t),hb⟩
  exact ⟨fun i => (a i).1,fun i => (a i).2,
    ⟨hp.mono fun _ hi => hi.1,z.physical,z.signed,z.center,z.dimension⟩,
    hp.mono fun _ hi => hi.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart
end
