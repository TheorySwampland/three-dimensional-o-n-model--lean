module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Converge

/-! Pass the raw output and its averaged input to the same
stationary law. Every moment equation follows from this single
limit and the finite source estimates. -/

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

omit [Nonempty A] in
theorem follows_succ {p : ℕ → Letters A} {V : ∀ i, Hilbert (p i)}
    (h : Follows atTop p q V W) :
    Follows atTop (fun i => p (i+1)) q (fun i => V (i+1)) W := by
  intro ε hε
  obtain ⟨S,F,H,ht,hv,hw⟩ := h ε hε
  have hs := tendsto_add_atTop_nat 1
  exact ⟨S,fun i => F (i+1),H,fun x => (ht x).comp hs,hs.eventually hv,hw⟩

structure Output (x : Process β a t s) (v : Hilbert (x.law 0)) (d D : ℝ)
    (hc : Meet.Mixing.Interior K) (q : Letters A) (W : Hilbert q) : Prop where
  kernel : Approaches atTop x.interior hc
  words : Words atTop x.law q
  vectors : Follows atTop x.law q (x.run v) W
  decay : 0 < d
  uniform : ∀ i, Tier.Slim (x.strict i) 2 d D (x.run v i)

variable {x : Process β a t s} {v : Hilbert (x.law 0)}

theorem Output.averaged (h : Output x v d D hc q W) (hq : Trace.Strict q) :
    Follows atTop x.law q (fun i => recycle β (x.strict i) (x.run v i)) (recycle β hq W) :=
  follows_average h.words x.strict hq x.symmetric h.decay h.vectors h.uniform

theorem Output.recorded (h : Output x v d D hc q W) (hr : r.kernel = rule hc 0)
    (hm : Matches s J G) (hh : Homogeneous q) (hq : Trace.Strict q) (hs : K.push q = q)
    (hk : 2 ≤ k) :
    Recorded (Carrier.Balance.Phase.schedule a.j) r hq k (a.decay k) (2*a.amount A U m s.length k)
      (W - Carrier.advance hh hq hs (recycle β hq W)) :=
  from_history (hp := x.strict) (hp' := fun i => x.strict (i+1))
    (p' := fun i => x.law (i+1)) (V' := fun i => x.run v (i+1)) t hr hm h.kernel x.fit
    h.words (fun S y => (h.words S y).comp (tendsto_add_atTop_nat 1))
    (h.averaged hq) (follows_succ h.vectors) hh hq hs x.push (x.run_succ v) hk

theorem updates {l : Filter ℕ} {z : ℕ → Letters A} (hz : ∀ i, Trace.Strict (z i))
    {Y : ∀ i, Hilbert (z i)} (t : Carrier.Balance.Track A r J b G)
    (hr : r.kernel = rule hc 0) (hm : Matches s J G)
    (h : ∀ᶠ i in l, ∃ (x : Process β a t s) (v : Hilbert (x.law 0)),
      Output x v d D hc (z i) (Y i)) :
    Updates β (Carrier.Balance.Phase.schedule a.j) r K l hz Y := by
  intro k hk
  have hp := a.amount_pos A U m s.length (2*k)
  refine ⟨_,a.decay_pos (k := 2*k) (by omega),_,mul_pos zero_lt_two hp,?_⟩
  filter_upwards [h] with i hi hh hs
  obtain ⟨x,v,hx⟩ := hi
  exact hx.recorded hr hm hh (hz i) hs (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
