module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Measurement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum.Bootstrap
import Mathlib.Tactic.Positivity

/-! Record the fixed point before undoing the averaging of the
last source. The band for a higher moment may require a smaller
parameter interval, while this fixed point stays unchanged. -/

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

open Tier (Slim Respects)
open Spectrum (Base Band Admitted)

variable {x : Process β a t s} {y : Base β K q} {n : ℕ}

section

local notation "Z₀" => forcing y.strict y.strict J b s a.j
local notation "Z₁" => y.project Z₀

def Settled (β : Group3 →* Equiv.Perm A) (a : Bounds) (K : Channel (width m) A)
    (J : Word A m → Law U) (b : U → A) (s : List (Stage (Word A m × U)))
    (d D : ℝ) (q : Letters A) (W : Hilbert q) : Prop :=
  ∃ (y : Base β K q) (V : Hilbert q),
    Certified a y.strict y.strict (rule y.interior 0) J b s ∧
    Admitted y V ∧ V = y.step V + y.project (forcing y.strict y.strict J b s a.j) ∧
    Slim y.strict 8 d D V ∧
    W = restore y.symmetric y.respects V (forcing y.strict y.strict J b s a.j)

def Bands {ι : Type} (β : Group3 →* Equiv.Perm A) (K : Channel (width m) A)
    (l : Filter ι) (z : ι → Letters A) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ n : ℕ, ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∀ᶠ i in l, ∀ y : Base β K (z i), Nonempty (Band y k n c C)

theorem settled (hs : Certified a y.strict y.strict (rule y.interior 0) J b s)
    {v : Hilbert (x.law 0)}
    (h : Comparison.Arrival y x.strict (x.orbit y.respects v) Z₁ 8 d D W) :
    Settled β a K J b s d D q (restore y.symmetric y.respects W Z₀) :=
  ⟨y,W,hs,h.admitted,h.fixed,h.limit,rfl⟩

end

/-! Apply the two damping estimates on a common subspace at each
prescribed moment and put back the unaveraged terminal source. -/

section

local notation "Z₀" => forcing y.strict y.strict J b s a.j
local notation "Z₁" => y.project Z₀

local notation "p₀" => 4*(2*k)

omit [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem raised (β : Group3 →* Equiv.Perm A) (K : Channel (width m) A)
    (a : Bounds) (J : Word A m → Law U) (b : U → A) (s : List (Stage (Word A m × U)))
    (n : ℕ) (hk : 2 ≤ k) (hc : 0 < c) (hC : 0 < C) (hd : 0 < d) (hD : 0 < D) :
    ∃ e > (0:ℝ), ∃ E > (0:ℝ), ∀ {q : Letters A} {W : Hilbert q},
      (∀ y : Base β K q, Nonempty (Band y (2*k) n c C)) →
      Settled β a K J b s d D q W → ∀ hq : Trace.Strict q, Slim hq k e E W := by
  let r := min d (a.decay p₀/2)
  let R := max D (projectedCost (a.decay p₀) (2*a.amount A U m s.length p₀))
  have hr : 0 < r := lt_min hd (half_pos (a.decay_pos (by omega)))
  have hR : 0 < R := hD.trans_le (le_max_left _ _)
  obtain ⟨H,hH,N,hcut⟩ := Spectrum.cut m n hc hC hr
  have ht := a.decay_pos (k := k) (by omega)
  have hL : 0 ≤ (2*a.amount A U m s.length k) := (mul_pos zero_lt_two (a.amount_pos A U m s.length k)).le
  have he : 0 < r/k := div_pos hr (by positivity)
  have hE := Spectrum.budget_pos hc hC.le hH.le hR
  refine ⟨restoreRate (r/k) (a.decay k),restoreRate_pos he ht,
    restoreCost (Spectrum.budget c C H R) (a.decay k) (2*a.amount A U m s.length k),restoreCost_pos hE ht hL,?_⟩
  rintro q W hg ⟨y,V,hs,hv,hf,hw,rfl⟩ hq
  obtain ⟨g⟩ := hg y
  have hu : Slim y.strict p₀ r R (y.project (forcing y.strict y.strict J b s a.j)) :=
    (effective (y := y) hs (by omega : 2 ≤ p₀)).mono (min_le_right _ _) (le_max_right _ _)
  have hy := g.bootstrap hk hc hC.le hr hH.le hcut hv (admitted_forcing (y := y) hs) hf
    (hw.mono (min_le_left _ _) (le_max_left _ _)) hu
  exact restore_slim y.symmetric y.respects hk ht hy (hs.centered hk).2.1

end

/-! The bound is uniform on the eventual set chosen for this order.
No intersection of countably many parameter neighborhoods is used. -/

section

local notation "Z₀" => forcing y.strict y.strict J b s a.j
local notation "Z₁" => y.project Z₀

variable {l : Filter ℕ} {z : ℕ → Letters A} {V : ∀ i, Hilbert (z i)}

omit [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem stationary_moments (hz : ∀ i, Trace.Strict (z i)) (hd : 0 < d) (hD : 0 < D)
    (g : Bands β K l z) (h : ∀ᶠ i in l, Settled β a K J b s d D (z i) (V i)) :
    Moments l hz V := by
  intro k hk
  obtain ⟨n,c,hc,C,hC,hg⟩ := g (2*(2*k)) (by omega)
  obtain ⟨e,he,E,hE,hh⟩ := raised β K a J b s n (by omega : 2 ≤ 2*k) hc hC hd hD
  refine ⟨e,he,E,hE,?_⟩
  filter_upwards [hg,h] with i hi hs
  exact hh hi hs (hz i)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
