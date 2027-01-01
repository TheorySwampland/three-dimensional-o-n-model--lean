module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Certificate

/-! A single fixed upper tree comparison supplies the full finite
experiment criterion. Neither the long unpriced tail nor the
number of tasks in that tail enters the analytic inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m}
    {A P S : Finset L.Index} {r r' : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G}

open Experiment (PricesAt)
open Real (exp)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Z : Finset Site}
    {k : ℕ} {p : PricesAt B m Z} {D : Finset ↥Z} {χ δ C : ℝ}
    {hν : IsFreeBoundaryState betaChi ν}

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

open LayerBridge.Exterior (read)

namespace Window

open Filter

variable {ι : Type*} {l : Filter ι} {j a : ℕ} {c ε : ℝ}
    {W : ι → Finset Site} {depth : ι → ℕ} {rows : ∀ i, Experiment.Rows ((region L (W i)).grow (depth i + 1)) B}

open Layer (Spot Room ScaleMap)

variable {T : Type} {R τ : ℝ} {d K N r₀ V : ℕ}
    {M : Layout T} {s : List (History.Stage (Word B m × U))}
    {H : Shield.Lattice.Mesh T R K} {π₀ : ScaleMap H τ r₀} {i : ι}
    {q : T → Spot ((region L (W i)).grow (depth i + 1)) s.length}
    {g : Room q H π₀ M} {E : Epoch _ q M N (depth i) d}
    {hz : ∀ z ∈ Z, (depth i + 1,z) ∈ ((region L (W i)).grow (depth i + 1)).nodes}

theorem Available.tables (h : Available hν t l L W depth rows p j a c ε χ i)
    (hl : L.Separate) (hk : depth i ≤ N) (hu : Unpriced ρ (rows i) (depth i))
    (hf : ∀ I : Finset T, (I.filter fun v => M.level v < M.pivot).card ≤ V)
    (hc : 0 < c) (he : 0 < ε) (hχ : χ ≤ 1)
    (hv : 2*V ≤ a) (hp : (3:ℝ)^Z.card ≤ c * exp a) (hj : 2*M.width*a+d ≤ j)
    (ht : Certificate g E hz a c ε (Match ν t l L W depth rows p j χ i)) :
    Tables hν t (rows i) p g E hz c ε χ := by
  have hs := (region L (W i)).grow_separate (separate L _ hl) (depth i+1)
  refine Cut.Tests.tables (ht.tests hν hs hk hc he ?_) hν hs hu hf hc.le hχ hv hp
  intro I δ hi D A ha hd hm
  exact h D A δ (budget hi) hd (fun x hx => (ha x hx).trans (Nat.add_le_add_left hj _)) hm

end Window

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
