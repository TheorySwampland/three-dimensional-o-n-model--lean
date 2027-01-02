module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Base.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Pay the first time on the full physical range, and pay the last few cell sizes at any smaller prescribed exponential rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Base

open Filter Finset PowerSeries Reference WordJet
open Real (exp)
open scoped Classical Topology

variable {j K k i s h d n m : ℕ} {M D A₀ ε C₀ : ℝ}
open TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {T : ℕ → ℕ}
    {L : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {S : Finset Site} {x y : X} {a : Fin 2 → A → ℝ} {u : List Signal.Mark}
open Critical Network
open Network.Flow.Mark (Book)

variable [MeasurableSpace A] [MeasurableSingletonClass A] {κ : Type} [Fintype κ]
    {F : Flow.Frame κ} {b : Book κ} {q : ℕ × ℕ → Letters A}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → (↥(box (j^2)) → A) → Direction}

theorem Sample.start (h : Sample l T L a U q V k) (hE : F.ends = b.ends)
    (hK : 1 ≤ K) :
    Band.Started l T (measured F b a U V) F K k := by
  constructor
  · refine ⟨2*Real.log F.period*total F k,?_⟩
    filter_upwards [h.scale hE hK (Real.log_pos F.period_gt)]
      with z ht x hx y hy i hi c r hr
    refine ht x hx y hy i hi ?_ c r hr
    rw [mul_comm,Real.exp_natCast_mul,Real.exp_log F.period_pos]
    exact Band.below_top ..
  intro ε hε
  have hn : 0 < (total F k:ℝ) := Nat.cast_pos.mpr (by unfold total; omega)
  let δ := ε/(2*total F k)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : 2*δ*total F k = ε := by
    unfold δ
    field_simp
  filter_upwards [h.scale hE hK hδ,
    late_high.eventually (Relay.Clock.polynomial hδ F.period K)] with z ht hz x hx y hy i hi hs
  rw [he] at ht
  exact ht x hx y hy i hi (hs.le.trans hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Base
end
