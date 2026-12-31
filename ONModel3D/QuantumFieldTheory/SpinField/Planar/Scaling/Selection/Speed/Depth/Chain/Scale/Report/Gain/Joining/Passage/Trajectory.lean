module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Growth

/-! The source converges strongly in the varying letter spaces.
Use the same finite correction before and after taking the limit. -/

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

open Tier (Respects Slim)
open Carrier.Balance (blockTable)
open Recovery.Layer.Band.Tree (group)
open Meet.Taylor (table)

variable {x : Process β a t s} {v : Hilbert (x.law 0)} {hK : Respects β K}
    {hq : Trace.Strict q}

section

local notation "Z₀" => forcing hq hq J b s a.j
local notation "D₀" => 2*a.amount A U m s.length 2

theorem Process.predicted_limit (hw : Words atTop x.law q) (hk : Approaches atTop x.interior hc)
    (hr : r.kernel = rule hc 0) (n : ℕ) (y : Word A n) :
    Tendsto (fun i => predicted b s (Carrier.Balance.Phase.schedule a.j)
      (x.strict i) (x.strict (i+1)) (History.retarget t (rule (x.interior i) 0)) n y) atTop
      (𝓝 (predicted b s (Carrier.Balance.Phase.schedule a.j) hq hq J n y)) := by
  have hu (w : Word A m) (z : A) :
      Tendsto (fun i => (rule (x.interior i) 0 w).mass z) atTop (𝓝 ((r.kernel w).mass z)) := by
    rw [hr]
    exact hk w z
  exact History.correction_limit (P := fun i => blockTable (x.law i) (x.strict i) m n)
    (Q := blockTable q hq m n)
    (T := fun i => table (x.law (i+1)) (x.strict (i+1)) (box n)) (T₀ := table q hq (box n))
    (K := fun i => History.retarget t (rule (x.interior i) 0)) (J := J)
    (fun w => hw _ ((group A n m).symm w)) (History.retarget_limit t hu)
    (fun z => (hw _ z).comp (tendsto_add_atTop_nat 1)) b s _ (History.origin n) y

theorem Process.input_limit (hw : Words atTop x.law q) (hk : Approaches atTop x.interior hc)
    (hr : r.kernel = rule hc 0) (hs : Certified a hq hq (rule hc 0) J b s) :
    Follows atTop (fun i => x.law (i+1)) q x.input Z₀ := by
  have hz : Tendsto (fun n : ℕ => D₀*exp (-(a.decay 2*n))) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => a.decay 2*(n:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (a.decay_pos (by decide))
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul D₀
  have hw' : Words atTop (fun i => x.law (i+1)) q :=
    fun S y => (hw S y).comp (tendsto_add_atTop_nat 1)
  refine Follows.of_close fun ε hε => ?_
  obtain ⟨n,hn⟩ := (hz.eventually_lt_const hε).exists
  refine ⟨_,_,centered_limit hw' (fun y => Process.predicted_limit (hq := hq) hw hk hr n y),
    .of_forall fun i => ?_,?_⟩
  · have ht := ((x.fit i).centered (k := 2) le_rfl).2.2 n
    rw [Joining.Projection.centered_source (x.strict i) (x.strict (i+1))
      (History.retarget t (rule (x.interior i) 0)) b s a.j n] at ht
    exact (Meet.Reading.Orbit.Moment.two_le le_rfl ht.1).trans (ht.2.trans hn.le)
  have ht := (hs.centered (k := 2) le_rfl).2.2 n
  rw [Joining.Projection.centered_source hq hq J b s a.j n] at ht
  exact (Meet.Reading.Orbit.Moment.two_le le_rfl ht.1).trans (ht.2.trans hn.le)

end

/-! A uniform bound and convergence for the group averages give
the required output for the original unaveraged recurrence. -/

section

local notation "Z₀" => forcing hq hq J b s a.j
local notation "D₀" => 2*a.amount A U m s.length 2

theorem Process.addition_limit (hK : Respects β K) (hq' : Symmetric β q)
    (hw : Words atTop x.law q) (hk : Approaches atTop x.interior hc)
    (hr : r.kernel = rule hc 0) (hs : Certified a hq hq (rule hc 0) J b s) :
    Follows atTop (fun i => x.law (i+1)) q (x.addition hK) (hq'.projection hK Z₀) := by
  have ha := follows_average (fun S y => (hw S y).comp (tendsto_add_atTop_nat 1))
    (fun i => x.strict (i+1)) hq (fun i => x.symmetric (i+1)) (a.decay_pos (k := 2) (by decide))
    (Process.input_limit hw hk hr hs) (x.input_bound le_rfl)
  rw [← recycle_eq hq' hK (k := 2) le_rfl (a.decay_pos (by decide))
    (hs.centered le_rfl).2.1]
  exact ha.congr (.of_forall fun i => (x.addition_eq hK i).symm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem Process.orbit_output (hi : ∀ i, Respects β (x.channel i)) (hq' : Symmetric β q)
    (hw : Words atTop x.law q) (hk : Approaches atTop x.interior hc)
    (hr : r.kernel = rule hc 0) (hs : Certified a hq hq (rule hc 0) J b s)
    (hc' : 0 < c) (hd : 0 < d) (hv : Slim (x.strict 0) 2 c C v)
    (hy : ∀ i, Slim (x.strict i) 2 d D (x.orbit hK v i))
    (hf : Follows atTop x.law q (x.orbit hK v) W) :
    Output x v (min c (restoreRate d (a.decay 2))) (max C (restoreCost D (a.decay 2) D₀))
      hc q (restore hq' hK W Z₀) := by
  refine ⟨hk,hw,follows_of_succ ?_,lt_min hc' (restoreRate_pos hd (a.decay_pos (by decide))),
    Process.uniform_output hi le_rfl hc' hd hv hy⟩
  have hu := Process.input_limit hw hk hr hs
  have ha := Process.addition_limit hK hq' hw hk hr hs
  refine ((follows_succ hf).add (hu.sub ha)).congr (.of_forall fun i => ?_)
  have hrun := Process.run_original (x := x) (v := v) (hK := hK) (k := 2)
    (B := fun _ => D) hi le_rfl hc' hd hv hy i
  rw [hrun,Process.original,restore,Process.addition]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
