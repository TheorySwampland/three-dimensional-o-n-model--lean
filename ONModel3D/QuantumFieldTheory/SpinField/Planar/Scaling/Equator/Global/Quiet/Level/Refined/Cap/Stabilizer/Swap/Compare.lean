module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Limit
import Mathlib.Tactic.Linarith

/-! Pass to simultaneous dyadic samples. The discrepancy between the two annular readings tends to zero by the two physical decay estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap

open Set Metric Filter
open Refined.Cell (tile anchor anchor_mem envelope Resolves index sheets wide)
open Refined.Valuation (edge)
open Refined.Refinement (Length restrict ignores_restrict mem_live)
open Refined.Section (Axis)
open Refined.Reading (axisCenter)
open Refined.Congruence (LevelIndex Scene Priced original straight_rule drawnAt straight Drawn)
open Refined.Transverse (Circles)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Cap.Window (ring Fixture middle)
open scoped Classical Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {c : ℂ} {s a m b R u t C r i o δ η : ℝ} {σ : Bool}
    {K : Finset (ℂ × ℝ)}

local notation "T" => ring c i o
local notation "E" => ball c b
local notation "P" => placed (planeNet G.net) t

open UniqueCFT.Geometry.Wedge (Motion)
open Refined.Congruence (normalized spaced prices)
open Refined.Dyadic (step)

variable {U : Motion H} {η' d : ℝ}

variable [TopologicalSpace.SeparableSpace H] (h : Scene G x t u) (h' : Scene G (U x) t u)
    (q : Actor (placed (planeNet G.net) t) G.vacuum U c b)
    (g : Pair (placed (planeNet G.net) t) u c b δ i o) (hn : Narrow b i o)
include h h' q g hn

theorem pair (hk : Dyadic.Original (envelope u) E K) (hd : 2*a ≤ δ)
    (hs : Clearance K c b true a m s R) (hs' : Clearance K c b false a m s R)
    (hp : Priced P x G.vacuum K E s R η) (hp' : Priced P (U x) G.vacuum K E s R η') :
    ∃ v w, Window.Sample P x G.vacuum u a E T v ∧
      Window.Sample P (U x) G.vacuum u a E T w ∧ |v-w| ≤ η+η' := by
  obtain ⟨v,hv⟩ := install h g hn hd hk hs hp
  obtain ⟨w,hw⟩ := install h' g hn hd hk hs' hp'
  have he := motion q hn (hs.pos.trans_le hs.second.1)
    (by linarith only [hs.first.2,hs.second.1]) v w
  rw [he] at hv
  refine ⟨v.value,w.value,⟨v.ι,v.finite,v.dec,v.D,_,v.fixture.trimmed,rfl⟩,
    ⟨w.ι,w.finite,w.dec,w.D,_,w.fixture.trimmed,rfl⟩,?_⟩
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hv,abs_le.mp hw]

theorem compare (hd : d ∈ Ioo (1:ℝ) 2) (ha : Select.Aligned u d E) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∃ v w, Window.Sample P x G.vacuum u (step d n) E T v ∧
        Window.Sample P (U x) G.vacuum u (step d n) E T w ∧ |v-w| ≤ η n := by
  obtain ⟨K,hk,hk₀⟩ := ha
  obtain ⟨R,_,hb⟩ := Dyadic.bounded K
  let L := max 24 R
  have hl : 24 ≤ L := le_max_left ..
  have hu (i) (hi : i ∈ K) : ‖i.1‖ ≤ L ∧ i.2 ≤ L :=
    ⟨(hb i hi).1.trans (le_max_right ..),(hb i hi).2.trans (le_max_right ..)⟩
  have hc : ‖c‖ ≤ 2 := by
    rw [← dist_zero_right]
    linarith only [g.target.room,hn.positive]
  have hx := offset hn.positive hn.small hc hl hu
  have he := Circles.ball c hn.positive
  obtain ⟨p,ht,hp⟩ := prices h.decay he K hl
  obtain ⟨r,ht',hr⟩ := prices h'.decay he K hl
  have hs := Dyadic.tends one_pos
  have hv := ((Dyadic.tends (zero_lt_one.trans hd.1)).mono_right
    nhdsWithin_le_nhds).eventually_lt_const (half_pos g.step)
  refine ⟨fun n => p (step 1 n)+r (step 1 n),by
    have hh := (ht.comp hs).add (ht'.comp hs)
    rw [add_zero] at hh
    exact hh,?_⟩
  filter_upwards [hs.eventually hx,hs.eventually hp,hs.eventually hr,spaced hk₀,hv]
    with n hh hp hr h₁ hv
  obtain ⟨m,hm,hm'⟩ := hh _ (normalized hd n) h₁
  exact pair h h' q g hn hk (by linarith only [hv]) hm hm' hp hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
