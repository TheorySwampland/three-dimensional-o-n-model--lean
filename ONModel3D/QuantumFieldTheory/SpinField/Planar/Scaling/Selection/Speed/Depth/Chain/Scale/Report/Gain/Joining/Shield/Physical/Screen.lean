module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Tables
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Choose the cutoff for every physical probe at once. The same
geometric band controls the loss from deleted prices and the
additional private rows of a singleton. -/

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

open Layer (Sensor Spot Room Issue ScaleMap)
open Layer.Issue (source)
open Shield.Lattice (point size)

variable {T : Type} {R c ε θ τ : ℝ} {d ℓ K N r₀ : ℕ}
    {M : Layout T} {s : List (History.Stage (Word B m × U))}
    {q : T → Spot L s.length} {σ : Sensor L}
    {H : Shield.Lattice.Mesh T R K} {π₀ : ScaleMap H τ r₀}
    {g : Room q H π₀ M} {E : Epoch L q M N k d}
    {hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes}
    {w : T → Raw.Weight L.region (L.State B U)}

theorem allowance_mono {x y : ℝ} (n : ℕ) (h : x ≤ y) (hx : 0 ≤ x) :
    allowance n x ≤ allowance n y := by
  exact div_le_div_of_nonneg_right (min_le_min le_rfl (Real.log_le_log (by positivity)
    (add_le_add le_rfl h))) (by positivity)

def Tables.screening (h : Tables hν t r p g E hz c ε χ)
    (hm : 0 < m) (hx : g.cell = point L ℓ N)
    (hs : ∀ i, H.side i = size m ℓ N (L.level (source (q i).home)))
    (hl : L.Separate) (hu : Unpriced ρ r k)
    (hf : ∀ i, (q i).Fits σ) (hr : Sensor.Reads σ r)
    (hw : ∀ z : ↥Z, ∀ y, p.factor z y ∈ Set.Icc (exp (-C)) (exp C))
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (ht : C ≤ allowance (2*slots m d R) (ε/32))
    (hj : ∀ i, M.pivot ≤ M.level i →
      (∫ x, (Spot.probes σ b s q w i).hit θ x ∂(r.restart t p k hν).base.law) ≤ ε) :
    Screening (r.restart t p k hν) M (Spot.probes σ b s q w) (Room.report q σ b w)
      r₀ d θ (loss c) χ ε := by
  have hfit := g.fits t hf hr
  have hrd (i) (hi : M.level i ≤ M.last) :
      reads b (g.region.marks i) ((frames g E).cut i) (Room.report q σ b w i) :=
    (E.above i hi).reads
  refine g.screening hf hr (fun i hi => ⟨_,E.above i hi⟩) hj ?_ ?_
  · refine (frames g E).upper_group hfit hrd hw hC hc hε h.upper ?_
    exact fun i ha hb h' => (h.shallow i ha hb h').weaken (by linarith)
  refine (frames g E).lower_group (shadows hz) hfit hrd hw hC hc hε
    (overlap (h := E) g hm hx hs hl hz)
    (ht.trans (allowance_mono _ (by linarith) (by positivity))) ?_ ?_
  · intro j S hb I hi hp hl hc hn ha
    exact (h.lower hb I hi hp hl hc hn ha).unpriced hu (earlier_bottom ha hp)
  intro i hp he hs ha
  refine ((h.crossing i hp he hs ha).unpriced hu (earlier_bottom ha ?_)).weaken (by linarith)
  intro j hj
  rwa [mem_singleton.mp hj]

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
