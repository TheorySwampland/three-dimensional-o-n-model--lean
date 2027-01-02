module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Compare

/-! The limiting edge in a fixed symmetric annulus is invariant under inversion in its middle circle, with the state moved by the same unitary. -/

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



variable [TopologicalSpace.SeparableSpace H]

theorem converge (h : Scene G x t u) (hb : 0 < b) (hd : d ∈ Ioo (1:ℝ) 2)
    (ha : Select.Aligned u d E) {v : ℕ → ℝ}
    (hv : Window.Series P x G.vacuum u (step d) E T v) :
    Tendsto v atTop (𝓝 (Window.edge P x G.vacuum u (step d) E T)) := by
  obtain ⟨K,hk,hs⟩ := ha
  have ht := zero_lt_one.trans hd.1
  have hh := Dyadic.budget h.decay ht h.ratio hk hs
  have hg := Window.Plan.of_budget (Reading.Detects.placed h.state.actual h.state.scale)
    (Dyadic.tends ht) hh T
  exact Window.limit h.state (Circles.ball c hb) hg hv

theorem equal (h : Scene G x t u) (h' : Scene G (U x) t u) (q : Actor P G.vacuum U c b)
    (g : Pair P u c b δ i o) (hn : Narrow b i o)
    (hd : d ∈ Ioo (1:ℝ) 2) (ha : Select.Aligned u d E) :
    Window.edge P x G.vacuum u (step d) E T =
      Window.edge P (U x) G.vacuum u (step d) E T := by
  obtain ⟨η,ht,hb⟩ := compare h h' q g hn hd ha
  let good (n : ℕ) (v w : ℝ) := Window.Sample P x G.vacuum u (step d n) E T v ∧
      Window.Sample P (U x) G.vacuum u (step d n) E T w ∧ |v-w| ≤ η n
  have hp (n : ℕ) : ∃ v w, (∃ a b, good n a b) → good n v w := by
    by_cases hm : ∃ a b, good n a b
    · obtain ⟨a,b,hv⟩ := hm
      exact ⟨a,b,fun _ => hv⟩
    exact ⟨0,0,fun h => (hm h).elim⟩
  choose v w hw using hp
  have hv : ∀ᶠ n in atTop, good n (v n) (w n) := hb.mono fun n hn => hw n hn
  have h₁ := converge h hn.positive hd ha (i := i) (o := o) (v := v) (hv.mono fun _ h => h.1)
  have h₂ := converge h' hn.positive hd ha (i := i) (o := o) (v := w) (hv.mono fun _ h => h.2.1)
  have hz : Tendsto (fun n => |v n-w n|) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ => abs_nonneg _) (hv.mono fun _ h => h.2.2) ht
  exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique (h₁.sub h₂).abs hz))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
