module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Chain
import Mathlib.Tactic.Positivity

/-! Insert the finite expansion and corrected rows in the actual
evolution. The enlarged box constant is the only quantity chosen
after the slope is fixed. -/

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

open History (Stage)
open Real (exp)

variable {s : List (Stage (Word B m × U))} {j L₀ : ℕ} {δ d E : ℝ}

theorem Actual.tables (h : Actual X l E₀ hq L (M+1) η C F)
    (hp : Private.Evolution l E₀ t u c q s j L₀ κ δ d E)
    (hC : 0 ≤ C) (hη : 0 < η) (ht : 2*L*C*η ≤ 1) (hF : 0 ≤ F)
    (hw : 1 < (width m:ℝ)) (hN : M ≤ N) (h₀ : 0 ≤ D₀)
    {D R : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hr : ∀ i n : ℕ, n ≤ ⌈((D+1)*width m + m)*(1+(i:ℝ))⌉₊ →
      ((box n).card:ℝ) * (width m:ℝ)⁻¹^i ≤ R)
    (i n : ℕ) (hn : n ≤ ⌈D*(1+(i:ℝ))⌉₊) :
    Passage.Tables hp.process hq i n
      ((max (F*exp 1/η) (2/η)*R + D₀)*(((width m:ℝ)^M)⁻¹)^i) := by
  have hv := (h.retained hp.path hC hη ht).volume (zero_lt_one.trans hw) hη hF
  have hm : 0 ≤ max (F*exp 1/η) (2/η) := le_trans (by positivity) (le_max_right _ _)
  exact BoxesAt.tables (x := hp.process) (Boxes.at hv hm hw hr)
    (rows_of_series (x := hp.process) c h₀ hp.budget.matchRule (fun _ => rfl) hN)
    hw hD (mul_nonneg hm hR) h₀ i n hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
