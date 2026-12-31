module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Floor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Symmetry

/-! The microscopic alphabet is read once, then the actual channel series
starts at layer zero. All strict and symmetric laws are shared. -/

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

variable {o : ∀ z, Frame (E₀ z) (Word B m) U 0}
    {p : Letters (Word B m)} {hp : Trace.Strict p}

theorem path_of_first [l.NeBot] (h : First l E₀ o t hp)
    (hk : ρ.kernel = rule hc 0)
    (hκ : 0 < κ) (hfloor : ∀ w y, κ ≤ (ρ.kernel w).mass y / 2)
    (hh : Homogeneous p)
    (hv : entries (q 0) = Trace.outputTable p ρ.kernel)
    (hs : ∀ i, (c.channel i).push (q i) = q (i+1))
    (he : Equivariant β l o) (hb : Tier.Respects β K)
    (hr : Records l E₀ t u)
    (ha : ∀ i z w y, Tendsto (fun j => ((E₀ j).rules i z w).mass y) l
      (𝓝 ((rule (c.interior i) 0 w).mass y))) :
    Path l E₀ t u c q κ := by
  have hl := lower c hκ (hk ▸ hfloor) (hk ▸ hv) hs
  refine ⟨hκ,hl,ground hv hh,symmetric c hs (h.symmetric he hk hb hv),hs,hr,ha,?_⟩
  exact fun n => h.zero (h₀ := Meet.Reading.positive (hl 0) hκ) hv n

theorem budget (t : Balance.Track B ρ J b G) (hk : ρ.kernel = rule hc 0)
    (hd : 0 < d) (hE : 0 < E) :
    ∃ s : List (Stage (Word B m × U)), History.Matches s J G ∧
      ∃ δ, Budget t s K hc δ d E := by
  obtain ⟨s,hs,hm,δ,hδ,hf⟩ := History.uniform_records t
  exact ⟨s,hm,δ,hk,hs,hδ,hf,hd,hE⟩

end Private

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
