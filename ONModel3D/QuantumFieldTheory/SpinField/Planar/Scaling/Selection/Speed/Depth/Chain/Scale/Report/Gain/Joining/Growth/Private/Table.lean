module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Path

/-! Every finite table converges on the same physical sequence. This
allows signed tests at any layer without another subsequence. -/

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

theorem Path.cylinder (h : Path l E₀ t u c q κ) (i : ℕ)
    (S : Finset Site) (g : (↥S → B) → ℝ) :
    Tendsto (fun j => ∑ w, (E₀ j).mass w * g (S.restrict ((E₀ j).read i w))) l
      (𝓝 (∑ x, entries (q i) S x * g x)) := by
  obtain ⟨N,hN⟩ := (StatisticalMechanics.eventually_subset_box S).exists
  rw [← Trace.entries_project (q i) hN g]
  have ht := h.prepared.layer_limit (hq := h.strict) h.reports h.zero i N
  have hv := tendsto_finsetSum univ fun x _ =>
    (ht.mass x).mul_const (g (Meet.Reading.project hN x))
  refine hv.congr fun j => ?_
  exact (mass_draws (E₀ j).mass ((E₀ j).view i N) (g ∘ Meet.Reading.project hN)).symm

end Private

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
