module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Incoming
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative.Terminal

/-! Annular estimates concern finite tables. Positivity at the
receiving law suffices to pass the conditional probabilities to the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open History (Stage)
open Carrier.Balance (Book)
open Carrier.Tier (Slim Respects)
open Joining.Projection (Certified Bounds forcing)
open Joining.Transport (rate target allowance)
open Real (log)
open scoped Classical Topology

open Carrier.Contact (Words)
open Meet.Reading (project)

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m M n L₀ : ℕ} {a₀ a : Bounds} {K : Channel (width m) A}
    {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U} {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {β : Group3 →* Equiv.Perm A} {q : Letters A}
    {x : Process β a t s} {B d c P Q : ℝ}

open Spectrum (Base Band)
open Seed (Tariff)
open Trial (Whole)

variable {u : Extent m a B d c} {y : Base β K q} {o : Entrance x a₀}
    {τ : Tariff} {e E C R H N : ℝ}

local notation "Y₀" => x.orbit y.respects o.vector
local notation "Z₀" => forcing y.strict y.strict J b s a.j
local notation "Z₁" => y.project Z₀
local notation "X₀" => target x.strict q B u.D Y₀

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem discrepancy_limit {p : ℕ → Letters A} (h : Words atTop p q)
    (hq : Trace.Strict q) {n N : ℕ} (hN : n ≤ N) (w : ℕ) :
    Tendsto (fun i => discrepancy (p i) (Critical.Cut.box_subset hN) (box w)) atTop
      (𝓝 (discrepancy q (Critical.Cut.box_subset hN) (box w))) := by
  unfold discrepancy Carrier.splice Carrier.inside
  refine tendsto_finsetSum _ fun x _ => ?_
  exact ((h _ x).sub ((h _ (project sdiff_subset x)).mul
    ((h _ _).div (h _ _) (hq _ _).ne'))).abs

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem annular_of_words {p : ℕ → Letters A} (h : Words atTop p q)
    (hq : Trace.Strict q) (ha : ∀ i, Annular (p i) c C) : Annular q c C := by
  intro w n N hw hn hN
  exact le_of_tendsto (discrepancy_limit h hq hN w) (.of_forall fun i => ha i hw hn hN)

structure TerminalTests (o : Entrance x a₀) (L₀ : ℕ) (p Z : ℝ) : Prop where
  first : Derivative.Final o.strict (J ∘ History.single) b L₀ p Z
  step : ∀ i, Derivative.Final (x.strict i)
    (History.retarget t (rule (x.interior i) 0)) b L₀ p Z

variable {p Z : ℝ}

theorem screened_annuli (hp : 0 < p) (hZ : 0 < Z) (L₀ : ℕ) :
    ∃ C > (0:ℝ), ∀ {x : Process β a t s} {o : Entrance x a₀},
      TerminalTests o L₀ p Z → ∀ i, Annular (x.law i) (p/2) C := by
  obtain ⟨C,hC,ha⟩ := Derivative.annular hp hZ L₀
  refine ⟨C,hC,?_⟩
  rintro x o h (_|i)
  · exact ha o.fit h.first
  · exact ha (x.fit i) (h.step i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
