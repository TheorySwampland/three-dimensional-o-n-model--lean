module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Channel

/-! Assemble the corrected process using the same limit and private rows
for the single-step inspections and the multiple-step terminal estimates. -/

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

structure Budget (t : Balance.Track B ρ J b G) (s : List (Stage (Word B m × U)))
    (K : Channel (width m) B) (hc : Meet.Mixing.Interior K)
    (δ d E : ℝ) : Prop where
  matchRule : ρ.kernel = rule hc 0
  disclosure : History.Disclosure (b ∘ Prod.snd) s
  price : 0 < δ
  floor : ∀ H : Word B m → Law B, (∀ w y, (ρ.kernel w).mass y / 2 ≤ (H w).mass y) →
    ∀ w z, δ ≤ (History.retarget t H w).mass z
  rate : 0 < d
  cost : 0 < E

variable [l.NeBot]

structure Evolution (l : Filter ι) (E₀ : ι → Experiment B m) (t : Balance.Track B ρ J b G)
    (u : ∀ j, ℕ → (E₀ j).State → Site → U)
    (c : Calibration.Series β hc M D₀) (q : ℕ → Letters B)
    (s : List (Stage (Word B m × U))) (j L₀ : ℕ) (κ δ d E : ℝ) : Prop where
  path : Path l E₀ t u c q κ
  budget : Budget t s K hc δ d E
  guards : ∀ i, Guarded l (fun z => frame t i (E₀ z) (u z)) b s j L₀ d E

namespace Evolution

variable (h : Evolution l E₀ t u c q s j L₀ κ δ d E)

def process : Passage.Process β
    (common j L₀ h.path.positive h.budget.price h.budget.rate h.budget.cost) t s where
  law := q
  strict := h.path.strict
  symmetric := h.path.symmetric
  channel := c.channel
  interior := c.interior
  push := h.path.push
  fit i := (h.path.inspected i (h.guards i)).certified h.path.positive h.budget.price
    h.budget.rate h.budget.cost (h.path.invariant i) (h.path.invariant (i+1)) (h.path.lower i)
    (h.budget.floor _ (by rw [h.budget.matchRule]; exact c.half i))
    h.budget.disclosure (h.path.reports i) (History.retarget_mean t _)

theorem projected (i : ℕ) :
    Joining.Projection.Inspected (h.process.strict i)
      (History.retarget t (rule (h.process.interior i) 0)) b s j L₀ d E :=
  h.path.inspected i (h.guards i)

theorem terminal (i : ℕ) {E' : ℝ} {w : ℕ} (hn : n ≤ N)
    (hs : ∀ᶠ z in l, Deep (E₀ z).mass ((frame t i (E₀ z) (u z)).terminal b) 0 w n E') :
    Deep (historyLaw (h.process.strict i)
      (History.retarget t (rule (h.process.interior i) 0)) N).mass
      (Joining.Shield.coarse (b ∘ Prod.snd)) 0 w n E' :=
  (h.path.aligned i).terminal b hn hs

theorem final (i : ℕ) :
    Joining.Derivative.Final (h.process.strict i)
      (History.retarget t (rule (h.process.interior i) 0)) b L₀ d E :=
  (h.path.aligned i).final (h.guards i)

theorem actual : Actual h.process l E₀ := ⟨h.path.prepared,h.path.zero⟩

end Evolution

end Private

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
