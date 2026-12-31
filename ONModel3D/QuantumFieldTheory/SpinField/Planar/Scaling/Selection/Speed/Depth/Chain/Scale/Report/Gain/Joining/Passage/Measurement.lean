module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Comparison.Arrival
import Mathlib.Tactic.Positivity

/-! The correction at the stationary law has all prescribed moments
and is in the centered symmetric space of the same transition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open History (Stage Matches predicted)
open Carrier.Contact (Words Follows)
open Carrier.Balance (Book Track NormLE)
open Joining.Projection (Certified Bounds forcing)
open Real (exp)
open scoped Classical Topology

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m j k M C₀ L₀ k₀ : ℕ} {a : Bounds} {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {r : Tier.Route A (Word A m)}
    {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {q : Letters A} {W : Hilbert q} {d D c C K₀ c₀ : ℝ}

open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Tier (average Symmetric)

variable {β : Group3 →* Equiv.Perm A}

section

open Tier (Slim Respects)
open Spectrum (Base Band Admitted)
open Meet.Taylor (table)
open Real (log)

variable {x : Process β a t s} {v : Hilbert (x.law 0)} {y : Base β K q}
    {B H L R f F E : ℝ} {n : ℕ}

local notation "Z₀" => forcing y.strict y.strict J b s a.j
local notation "Z₁" => y.project Z₀
local notation "Y₀" => x.orbit y.respects v

omit [MeasurableSpace U] [MeasurableSingletonClass U] in
set_option maxRecDepth 4096 in
theorem admitted_forcing (hs : Certified a y.strict y.strict (rule y.interior 0) J b s) :
    Admitted y Z₁ := by
  refine ⟨projected_zero y.symmetric y.respects y.strict (hs.centered (k := 2) le_rfl).1,?_⟩
  exact project_twice y.symmetric y.respects _

omit [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem effective (hs : Certified a y.strict y.strict (rule y.interior 0) J b s) (hk : 2 ≤ k) :
    Slim y.strict k (a.decay k/2) (projectedCost (a.decay k) (2*a.amount A U m s.length k))
      Z₁ :=
  project_slim y.symmetric y.respects hk (a.decay_pos (by omega)) (hs.centered hk).2.1

theorem effective_pos (a : Bounds) (A U : Type) [Fintype A] [Fintype U]
    [Nonempty A] [Nonempty U] (m n k : ℕ) (hk : 0 < k) :
    0 < projectedCost (a.decay k) (2*a.amount A U m n k) := by
  have hd := a.decay_pos hk
  have hr := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (half_pos hd)))
  have hb := a.amount_pos A U m n k
  unfold projectedCost
  positivity

end

/-! Use the original orbit on its own moving laws. A single
linear radius is used in all three readings of the clipped column. -/

section

open Tier (Slim Respects)
open Spectrum (Base Band Admitted)
open Joining.Transport (target rate Near Accurate allowance)
open Meet.Taylor (table)
open Real (log)

variable {x : Process β a t s} {v : Hilbert (x.law 0)} {y : Base β K q}
    {B H L R f F E : ℝ} {n : ℕ}

local notation "Z₀" => forcing y.strict y.strict J b s a.j
local notation "Z₁" => y.project Z₀
local notation "Y₀" => x.orbit y.respects v

local notation "G₀" => target x.strict q B D Y₀

theorem measurements (hi : ∀ i, Respects β (x.channel i)) (hk : 2 ≤ k)
    (hB : 1 < B) (hd : 0 < d) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hD : 0 ≤ D) (hdD : 15*log B ≤ d*D) (hm : 32 ≤ M)
    (hz : (Hilbert.sample (x.law 0) (x.strict 0)).law v = 0)
    (hn : ∀ i, Near (table (x.law i) (x.strict i) (box (Joining.Transport.radius D i)))
      (table q y.strict (box (Joining.Transport.radius D i))) (H*rate B M i))
    (hv : ∀ i, Slim (x.strict i) (2*(4*k)) d (R*(B^3)^i) (Y₀ i))
    (hu : ∀ i, Slim y.strict (4*k) f (F*rate B 2 i) (Spectrum.error y Z₁ G₀ i))
    (hg : ∀ i, ‖y.root (Spectrum.delta G₀ i)‖ ≤ E*rate B 2 i) :
    Comparison.Estimate y x.strict Y₀ Z₁ k M B D H (allowance d R H) d R f F E := by
  have ht (i : ℕ) := Balance.slim_lower (hv i) (by omega) (by omega : 2*k ≤ 2*(4*k))
  refine ⟨x.symmetric,x.orbit_invariant y.respects hi v,hn,?_,?_,hu,hg⟩
  · exact Joining.Transport.accurate hn hB hk hm hd hR hH hD hdD ht
      (x.orbit_center y.respects hz)
  · exact fun i => Balance.slim_lower (ht i) (by omega) (by omega : k ≤ 2*k)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
