module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Local.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Local.Actual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the half-order factor in the activity instead of increasing the error on small supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Filter Finset Reference Carrier Growth
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Meet.Taylor (table)
open Shield.Frontier.Letter (Register)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Topology Classical

variable {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {m L M : ℕ} {ι : Type} {l : Filter ι} {E₀ : ι → Experiment B m}
    {η C F : ℝ} {q₀ : Letters B} {hq : Trace.Strict q₀} {X : Type}

variable [Nonempty B] [l.NeBot] {U : Type} [Fintype U]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U} {t : Carrier.Balance.Track B ρ J b G}
    {q : ℕ → Letters B} {u : ∀ j, ℕ → (E₀ j).State → Site → U}
    {β : Group3 →* Equiv.Perm B} {K : Channel (width m) B} {hc : Meet.Mixing.Interior K}
    {N : ℕ} {D₀ κ : ℝ} {c : Calibration.Series β hc N D₀}


theorem RestrictedActual.retained (h : RestrictedActual X l E₀ hq L M η C F)
    (hp : Private.Path l E₀ t u c q κ)
    (hC : 0 ≤ C) (hη : 0 < η) (ht : 2*L*C*η ≤ 1)
    (i : ℕ) (S : Finset Site) (hS : S ⊆ box ((1+i)^2))
    (hn : S.Nonempty) (hs : (S.card:ℝ)*(((width m:ℝ)^M)⁻¹)^i ≤ η) :
    Retained (table (q i) (hp.strict i) S) (table q₀ hq S) S.card F
      (η / (S.card*((((width m:ℝ)^(i/2))⁻¹)*(((width m:ℝ)^M)⁻¹)^i))) := by
  have hw : 0 < (width m:ℝ) := by exact_mod_cast (show 0 < width m by unfold width; omega)
  apply retained_of_layers (l := l) X (card_pos.mpr hn) hC (by positivity) hη ht
  intro g hg
  obtain ⟨z,hz,he⟩ := h i S hS hn hs g hg
  refine ⟨_,z,hp.cylinder i S g,hz,?_⟩
  have hh (a b : ℝ) : schedule (C*a) b = schedule C (a*b) := by
    funext j
    unfold schedule
    ring
  filter_upwards [he] with j hj
  obtain ⟨n,R,hr,ht⟩ := hj
  rw [hh] at ht
  exact ⟨n,R,hr,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
