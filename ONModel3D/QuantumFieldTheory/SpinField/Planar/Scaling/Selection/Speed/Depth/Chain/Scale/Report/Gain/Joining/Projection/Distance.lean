module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Visible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Sensitivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Uniform pointwise bounds on readings, including rare words.
Take the limit only after applying a fixed continuous projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Finset Carrier.Balance
open UniqueCFT.Report (Law)
open Joining.Transport (Near)
open History (Stage origin atIndex Disclosure)
open Real (log)
open scoped Classical

variable {X : Type} {V : Finset Site} {δ ρ : ℝ}

open Filter MeasureTheory
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Joining.Transport renaming reading → readAt
open Joining.Transport (reading_bound reading_diff)
open Real (exp)
open scoped Topology
open Reference Carrier
open Recovery.Letter (Word)
open Tile (Sample record experiment format joint θ Residue)
open Critical.Cut (box_subset)
open Recovery.Layer.Band.Tree (combine)

variable {A U B : Type} [Fintype U] [Nonempty U] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {p : Letters A}
    {hp : ∀ S x, 0 < entries p S x} {m n j k : ℕ}
    {b : U → B} {l : List (Stage (Word A m × U))}
    {K : Word A m → Law U} {κ : ℝ}

variable [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {q : Letters B} {hq : ∀ S y, 0 < entries q S y} {H : Word A m → Law B}
    {a : Bounds} {ε : ℝ}

section

local notation "M₀" => a.height A U m l.length
local notation "F₀" => forcing hp hq K b l a.j
local notation "E₀" => a.amount A U m l.length k

theorem Certified.approximate (h : Certified a hp hq H K b l) :
    Tendsto (fun n => (Hilbert.tests q).expand (box n) (visible hp hq K b l a.j n))
      atTop (𝓝 F₀) := by
  have ht := (h.limit (k := 2) le_rfl).1
  have hg := ((Hilbert.sample q hq).law.continuous.tendsto _).comp ht
  simp_rw [← h.visible_eq]
  exact ht.sub (hg.smul tendsto_const_nhds)

theorem Certified.force_bound (h : Certified a hp hq H K b l) (n : ℕ) (y : Word B n) :
    |readAt hq n F₀ y| ≤ 2*M₀ := by
  have ht := (((Hilbert.sample q hq).average (box n) y).continuous.tendsto _).comp h.approximate
  exact le_of_tendsto ht.abs (.of_forall fun r => reading_bound hq (h.visible_bound r) n y)

theorem Certified.residual_bound (h : Certified a hp hq H K b l) (n : ℕ) (y : Word B n) :
    |readAt hq n F₀ y - visible hp hq K b l a.j n y| ≤ 4*M₀ := by
  refine (abs_sub ..).trans ((add_le_add (h.force_bound n y) (h.visible_bound n y)).trans_eq ?_)
  ring

end

/-! The finite readings of the two sources can be compared in the
first output law. Only the bounded residual of the second source
has to cross from one law to the other. -/

section

local notation "M₀" => a.height A U m l.length
local notation "F₀" => forcing hp hq K b l a.j
local notation "E₀" => a.amount A U m l.length k

variable {p' : Letters A} {q' : Letters B} {H' : Word A m → Law B}
    {hp' : ∀ S x, 0 < entries p' S x} {hq' : ∀ S y, 0 < entries q' S y}
    {K' : Word A m → Law U}

local notation "C₀" => a.sensitivity A U m l.length

theorem visible_distance (h : Certified a hp hq H K b l) (h' : Certified a hp' hq' H' K' b l)
    (hk : 0 < k) (he : 0 ≤ ε) (hv : Near (historyLaw hp K n) (historyLaw hp' K' n) (ε^k))
    (hc : ∀ w, ∑ u, |(K w).mass u - (K' w).mass u| ≤ ε^k) :
    Moment (table q hq (box n)) k ((6*C₀+20*M₀)*ε)
      (fun y => visible hp hq K b l a.j n y - visible hp' hq' K' b l a.j n y) :=
  adjusted_difference hv hk he (a.height_pos A U m l.length).le (a.sensitivity_pos A U m l.length).le
    (h.tails.bounded n) (h'.tails.bounded n) (law_charge h h' (pow_nonneg he _) hv hc)
    (reports h.reports h.output n) (reports h'.reports h'.output n)

theorem forcing_distance (h : Certified a hp hq H K b l) (h' : Certified a hp' hq' H' K' b l)
    (hk : 2 ≤ k) (he : 0 ≤ ε) (hv : Near (historyLaw hp K n) (historyLaw hp' K' n) (ε^k))
    (hc : ∀ w, ∑ u, |(K w).mass u - (K' w).mass u| ≤ ε^k) :
    Moment (table q hq (box n)) k
      (24*(C₀+4*M₀)*ε + 12*E₀*exp (-(a.decay k*n)))
      (fun y => readAt hq n F₀ y - readAt hq' n (forcing hp' hq' K' b l a.j) y) := by
  have hk' : 0 < k := by omega
  have hu : Near (table q hq (box n)) (table q' hq' (box n)) (ε^k) :=
    Near.image hv (reports h.reports h.output n) (reports h'.reports h'.output n)
  have hB : 0 ≤ 4*M₀ := mul_nonneg (by norm_num) (a.height_pos A U m l.length).le
  have hz := Near.moment (Near.symm hu) hk' he hB (h'.residual_bound n) (h'.visible_tail hk n)
  exact (compare_three hk' (h.visible_tail hk n) (visible_distance h h' hk' he hv hc)
    hz).mono (le_of_eq (by ring))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
