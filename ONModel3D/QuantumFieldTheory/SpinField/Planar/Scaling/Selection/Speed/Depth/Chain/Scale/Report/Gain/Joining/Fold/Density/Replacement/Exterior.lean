module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Replacement.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Cut
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! With the charge already clipped, replace the entire exterior product at once and restore the original indexing of the record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Replacement

open Finset WordJet TreeJet Critical Reference Real Filter
open Relay.Truncate (cut)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A X : Type} [Fintype A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A}
    {s j k : ℕ} {p : List Signal.Mark}
    {mark : Fin 2 → A → ℝ}
    {U : ℤ → Reference.Expansion ℕ A X}
    {B H ε σ : ℝ} {x : X} {z : Site}


variable [Nonempty A] {g C : ℕ} {D : ℝ}
local notation "Ring" => Survey.shell m g (Survey.thickness 4 j)
local notation "S₀" => Relay.Layout.domain m (C*j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem exterior (hb : Baseline U s (-(j:ℤ)))
    (hr : Still.Restored K Ring mark p hb x k (budget m C) B ε (D+1+H+σ+B))
    (hB : 1 ≤ B) (hrecord : Expense.Record K g j p)
    (hq : (TreeJet.table hb S₀ x).price (Kernel.reveal id) k 4 ≤ exp (H*j)^4)
    (h : Survey.sites K Ring p ⊆ S₀) (E : Finset (Survey.Index p))
    (hv : StatisticalMechanics.move z (box (j^2)) ⊆ S₀)
    (V : (↥(box (j^2)) → A) → Direction) :
    let T := Survey.panel K Ring mark p
    let Q := TreeJet.table hb S₀ x
    let G := Profile.test U s (-(j:ℤ)) (S := T.sites)
    let Z := Relay.center Q ((cut k (exp (σ*j)) ∘ V) ∘ crop hv)
    testNorm k 1 (Q.law (report (Still.channel h) (Still.values T G x E) * Z) -
      Q.law (report (Still.channel h) (Still.clipped T G x E B ε k j) * Z)) ≤
        exp (-D*j) := by
  intro T Q G Z
  have ha := centered_guard hv (exp_pos _).le hq (cut k (exp (σ*j)) ∘ V)
    (exp (σ*j)) (exp_pos _).le (fun _ => Relay.Truncate.cap (exp_pos _).le _)
  have hg : TreeJet.Layout.budget m 1 ≤ budget m C := le_max_left ..
  have hp : 1 ≤ budget m C := le_trans (by unfold TreeJet.Layout.budget; omega) hg
  have hj : 1 ≤ j := by have := hrecord.large'; omega
  rw [Still.clipped_selected]
  exact (hr.local_test hrecord (domain m C j) h E hv hp (size z hg hrecord.large) ha).trans
    (payment hB hj (retained_count hrecord E) H σ D)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Replacement
end
