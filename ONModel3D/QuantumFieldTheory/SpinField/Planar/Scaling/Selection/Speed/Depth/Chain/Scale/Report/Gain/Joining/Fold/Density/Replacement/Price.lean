module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Replacement.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Domain.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Domain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Price the actual full table in fourth moment, with the same enlargement parameter as the terminal measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Replacement

open Finset WordJet TreeJet Critical Reference Real Filter
open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Mixing (mean)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {S : Finset Site}
    {q : Letters A} {s j k : ℕ} {p : List Signal.Mark}
    {Y : Signal.Mark → ℕ × Finset Site} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Reference.Expansion ℕ A X}
    {B H ε M σ : ℝ} {x : X} {z : Site}


variable {l : Filter ℕ} {N : ℕ → ℕ}

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem broad (h : Survey.Broad l N U) (m C k : ℕ) :
    ∃ H > (0:ℝ), ∃ d : ℕ, ∀ᶠ s in l, ∀ j ∈ Icc d (N s),
      ∀ hb : Baseline U s (-(j:ℤ)), ∀ x : X, ‖x‖ ≤ 1 →
      (TreeJet.table hb (Relay.Layout.domain m (C*j)) x).price (Kernel.reveal id) k 4 ≤
        exp (H*j)^4 := by
  obtain ⟨H,hH,d,hd⟩ := h k 4 (Lag.Endcap.Domain.budget (TreeJet.Layout.budget m 1) C)
  refine ⟨H,hH,d,?_⟩
  filter_upwards [hd] with s hs j hj hb x hx
  rw [table_price]
  exact (hs j hj x hx _ ((Relay.Layout.domain_bound (m := m) (N := 1) le_rfl).trans
    (Lag.Endcap.Domain.window ..)) _ (Kernel.reveal id).privateLaw).trans
    (le_self_pow₀ (one_le_exp_iff.mpr (by positivity)) (by decide : 4 ≠ 0))

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem retained_count {g : ℕ} (h : Expense.Record K g j p) (E : Finset (Survey.Index p)) :
    E.card ≤ j :=
  (card_le_univ E).trans (by simpa [Survey.Index] using h.parcel.count)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Replacement
end
