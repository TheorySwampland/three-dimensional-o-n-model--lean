module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Regularity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Reference

/-! Share the restored potential between the positive trial and all
fixed point estimates. No higher moments of a second potential are used. -/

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

open Trial (Whole)
open History (single initial)
open Tier (zeroMean)
open Seed (Tariff)

variable {a₀ : Bounds} {τ : Tariff} {e E : ℝ}

open Tier (Slim Respects)
open Spectrum (Base Band Admitted)
open Joining.Projection (firstRate firstPrice firstRate_pos)

variable {x : Process β a t s} {y : Base β K q} {n : ℕ}

section

local notation "Z₀" => forcing y.strict y.strict J b s a.j
local notation "Z₁" => y.project Z₀

def routeRate (a₀ a : Bounds) (e d : ℝ) :=
  min (firstRate a₀ 2 e) (restoreRate d (a.decay 2))

def routePrice (a₀ a : Bounds) (A U : Type) [Fintype A] [Nonempty A] [Fintype U] [Nonempty U]
    (m n : ℕ) (e E D : ℝ) :=
  max (firstPrice a₀ (Word A m) U n 2 e E)
    (restoreCost D (a.decay 2) (2*a.amount A U m n 2))

theorem routeRate_pos (a₀ a : Bounds) (he : 0 < e) (hd : 0 < d) :
    0 < routeRate a₀ a e d :=
  lt_min (firstRate_pos a₀ le_rfl he) (restoreRate_pos hd (a.decay_pos (by decide)))

def Realized (β : Group3 →* Equiv.Perm A) (a₀ a : Bounds)
    (t : Carrier.Balance.Track A r J b G) (s : List (Stage (Word A m × U)))
    (hc : Meet.Mixing.Interior K) (τ : Tariff) (e E d D : ℝ) (q : Letters A)
    (W : Hilbert q) : Prop :=
  Reached β a₀ a t s hc τ e E (routeRate a₀ a e d)
    (routePrice a₀ a A U m s.length e E D) q W ∧ Settled β a K J b s d D q W

theorem Entrance.reaches (o : Entrance x a₀)
    (hi : ∀ i, Respects β (x.channel i)) (hw : Words atTop x.law q)
    (hk : Approaches atTop x.interior y.interior) (hr : r.kernel = rule y.interior 0)
    (hs : Certified a y.strict y.strict (rule y.interior 0) J b s)
    (he : 0 < e) (hd : 0 < d) (hf : Decays o.law 4 e E o.potential)
    (ht : Whole o.law o.potential τ.M τ.core τ.start τ.K τ.k τ.c)
    (h : Comparison.Arrival y x.strict (x.orbit y.respects o.vector) Z₁ 8 d D W) :
    Realized β a₀ a t s y.interior τ e E d D q (restore y.symmetric y.respects W Z₀) :=
  ⟨o.reached hi y.symmetric hw hk hr hs he hd hf ht
    (fun i => Balance.slim_lower (h.actual i) (by decide) (by decide : 2 ≤ 8)) h.follows,
    settled hs h⟩

end

/-! Take one actual representative on each good index and use the
same family for the annulus, the moment equations and both screens. -/

section

local notation "Z₀" => forcing y.strict y.strict J b s a.j
local notation "Z₁" => y.project Z₀

open Reflect.Readout (Reflected Separated)
open Reflect.Window (Standing scale)

theorem concludes {l : Filter ℕ} (w : ℕ → ℝ) (n : ℕ)
    {z : ℕ → Letters A} (hz : ∀ i, Trace.Strict (z i))
    (hM : 3 ≤ width m) (hK : 0 ≤ τ.K) (hc₀ : 0 < τ.c) (he : 0 < e) (hd : 0 < d) (hD : 0 < D)
    (t : Carrier.Balance.Track A r J b G) (hm : Matches s J G)
    (hr : r.kernel = rule hc 0)
    (h : ∀ᶠ i in l, ∃ W, Realized β a₀ a t s hc τ e E d D (z i) W)
    (g : Bands β K l z)
    {κ : ℝ} (hκ : 0 < κ) (hh : ∀ᶠ i in l, Homogeneous (z i)) (hl : ∀ᶠ i in l, Lower (z i) κ)
    (hs : ∀ᶠ i in l, K.push (z i) = z i)
    (ht : ∀ᶠ i in l, Symmetric β (z i) ∧ Reflected (z i) β)
    (hc' : 0 < c) (hC : 0 < C) (ha : ∀ᶠ i in l, covers r (z i) c C)
    (hg : ∀ σ ∈ Set.Ioc (0:ℝ) 1, ∀ c > (0:ℝ), ∀ J > (0:ℝ), ∀ L : ℝ,
      ∀ᶠ x in Gain.sample l w n L, Separated (z x.1.1) (scale σ x) c J) :
    ∃ V : ∀ i, Hilbert (z i), ∃ α > (0:ℝ), ∃ B > (0:ℝ),
      Standing β K r κ α B l w n z (fun i => canon (hz i) (V i)) ∧
      Paired β K hκ (Carrier.Balance.Phase.schedule a.j) r l z (fun i => canon (hz i) (V i)) := by
  classical
  let V (i : ℕ) : Hilbert (z i) :=
    if h : ∃ W, Realized β a₀ a t s hc τ e E d D (z i) W then h.choose else 0
  have hv : ∀ᶠ i in l, Realized β a₀ a t s hc τ e E d D (z i) (V i) := by
    filter_upwards [h] with i hi
    rw [show V i = hi.choose by simp only [V,dite_eq_left hi]]
    exact hi.choose_spec
  have hu := stationary_moments hz hd hD g (hv.mono fun _ hi => hi.2)
  exact ⟨V,reference w n hz hM hK hc₀ he (routeRate_pos a₀ a he hd) t hm hr
    (hv.mono fun _ hi => hi.1) hκ hh hl hs ht hc' hC ha hu hg⟩

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
