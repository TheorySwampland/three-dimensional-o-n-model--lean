module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Entrance

/-! The original channel and all later corrected steps share the same
positive private lower bound. The first potential stays on the large alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Finset Filter Reference Carrier
open Joining.Shield.Frontier (Ordered)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent combine group)
open Carrier.Balance (batch weave tape tape_mean)
open scoped Classical Topology

variable {B : Type} [Fintype B] {m i k N : ℕ}

open Meet.Taylor (table)
open Carrier.Balance (Image attach_mean)
open Joining.Projection (historyLaw costAt)
open Recovery.Layer.Band.Tree (child)
open History (Stage)

namespace Private

variable {D U : Type} [Fintype U] {r n R R' j L₀ : ℕ} {d E : ℝ}
    {e : Experiment B m}

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U} {t : Carrier.Balance.Track B ρ J b G}
    {ι : Type} {l : Filter ι} {E₀ : ι → Experiment B m}
    {q : ℕ → Letters B} {hq : ∀ j S y, 0 < entries (q j) S y}
    {H : ℕ → Word B m → Law B} {s : List (Stage (Word B m × U))}
    {u : ∀ j, ℕ → (E₀ j).State → Site → U}

open Meet.Terminal (rule)
open Recovery.Letter.Restart.Symmetry (Group3)
open Joining.Projection (common)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {β : Group3 →* Equiv.Perm B} {K : Channel (width m) B} {hc : Meet.Mixing.Interior K}
    {M : ℕ} {D₀ κ δ : ℝ} {c : Calibration.Series β hc M D₀}

open History (single)

variable {o : ∀ z, Frame (E₀ z) (Word B m) U 0}
    {p : Letters (Word B m)} {hp : Trace.Strict p}
    {κ₀ : ℝ} {j₀ : ℕ}

theorem Budget.original (h : Budget t s K hc δ d E) (w : Word B m) (z : U) :
    δ ≤ (J w).mass z := by
  have hf := h.floor ρ.kernel (fun x y => half_le_self ((ρ.kernel x).positive y).le) w z
  rw [History.retarget_self t] at hf
  exact hf

namespace Evolution

variable [l.NeBot] (h : Evolution l E₀ t u c q s j L₀ κ δ d E)

def source (a : First l E₀ o t hp)
    (hg : Guarded l o b (History.initial s) j₀ L₀ d E)
    (hh : Homogeneous p) (hκ : 0 < κ₀) (hl : Lower p κ₀)
    (hv : entries (q 0) = Trace.outputTable p ρ.kernel)
    (F : ∀ n, Word (Word B m) n → ℝ) :
    Passage.Entrance h.process (common j₀ L₀ hκ h.budget.price h.budget.rate h.budget.cost) where
  law := p
  strict := hp
  fit := (a.inspected hg).certified hκ h.budget.price h.budget.rate h.budget.cost
    hh (h.path.invariant 0) hl (fun w => h.budget.original (single w))
    h.budget.disclosure.initial (Tile.of_single hp (h.process.strict 0) hv)
    (fun w g => t.channel (single w) g)
  potential := F

theorem long (hs : Screens l E₀ L₀ d E) : Inspected h.process L₀ d E :=
  h.actual.full hs

end Evolution

end Private

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
