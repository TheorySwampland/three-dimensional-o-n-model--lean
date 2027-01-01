module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Schedule
import Mathlib.Tactic.Linarith

/-! The measured belt term is continuous when the same tail estimate holds throughout the stream. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage


open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Level.Read (SlitBound slit_prepared)
open Level.Read.Mix (gain direction norm_direction)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open scoped Topology ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x y : H} {X : ℕ → H} {P Q R B E L A : VonNeumannAlgebra H}
    {M : Set ℂ → VonNeumannAlgebra H} {s t C u : ℝ}

variable [TopologicalSpace.SeparableSpace H]
    {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {N S T V : Set ℂ} {c p : ℂ} {b d r : ℝ}
local notation "M₀" => planeNet G.net
local notation "W" => placed (planeNet G.net) s

open Refined.Dyadic (step)
open Refined.Surface (State)
open Refined.Section (charge)
open Cap.Reservoir (Schedule Sample tail)
open Cap.Window (Atoms ring)
variable {E₀ : Set ℂ} {δ i o : ℝ} {d₀ : ℕ → ℝ}

local notation "E₁" => ball c b
local notation "T₁" => ring c i o
local notation "W₀" => W (envelope u)

theorem belt (m : State G y s) (hr : Read.Dyadic.Regional G)
    (hΩ : ‖G.vacuum‖ = 1) (hy : ‖y‖ = 1) (ho : Reading.Ordinary W y G.vacuum u)
    (h : Stream B G.vacuum X x C) (ht : 0 < t)
    (j : Pair W u c b δ i o) (ha : Select.Aligned u t E₁)
    (hb : Window.Room W (envelope u) B)
    (hd : Uniform W G.vacuum X) (hx : Dyadic.Decay W x G.vacuum) :
    Tendsto (fun n => Window.edge W (X n) G.vacuum u (step t) E₁ T₁)
      atTop (𝓝 (Window.edge W x G.vacuum u (step t) E₁ T₁)) := by
  have he := Circles.ball c j.target.positive
  obtain ⟨D,_,hD⟩ := Refinement.length_exists he
  have hi : T₁ ⊆ envelope u := sdiff_subset.trans j.room
  have hw : Window.Room W T₁ B :=
    ⟨((m.net.placed m.scale).planar.isotone hi).trans hb.inside,
      hb.balls.mono fun _ hh _ hp => hh _ (closure_mono hi hp)⟩
  obtain ⟨d,h₁⟩ := schedules m hr h ht j.target.ratio ha hw hd
  have h₀ : Stream B G.vacuum (fun _ => x) x C :=
    ⟨h.unit,fun _ => h.unit,h.positive,tendsto_const_nhds,h.original,fun _ => h.original⟩
  have hx' : Uniform W G.vacuum (fun _ => x) := by
    intro k R hR
    obtain ⟨D,γ,hD,hγ,hg⟩ := hx k R hR
    exact ⟨D,γ,hD,hγ,hg.mono fun _ hs A B L h _ => hs A B L h⟩
  obtain ⟨d',h₂⟩ := schedules m hr h₀ ht j.target.ratio ha hw hx'
  have h₃ := ((Dyadic.tends ht).mono_right nhdsWithin_le_nhds).eventually_lt_const (half_pos j.step)
  obtain ⟨N,hN⟩ := eventually_atTop.mp h₃
  have hF (n : ℕ) (hn : N ≤ n) := Window.fixture m hΩ hy ho j (Dyadic.pos ht n)
    (by linarith only [hN n hn])
  have hA (n : ℕ) := Window.detected (Reading.Detects.placed m.vacuum m.scale) T₁
    (div_pos (Dyadic.pos ht n) (by norm_num : (0:ℝ)<8))
  have hv {v : H} (hv : ‖v‖ = 1) (n : ℕ) (hn : N ≤ n) (hu : Atoms W v T₁ (step t n/8)) :
      ∃ a, Sample W v G.vacuum u t E₁ T₁ n a := by
    obtain ⟨ι,hι,hι',D,_,f⟩ := hF n hn
    obtain ⟨g,hg⟩ := Window.fit f.mesh f.disk f.belt f.margin hv hu (hA n)
    exact ⟨_,ι,hι,hι',D,g,hg,rfl⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht₀ : 0 < ε/3 := by linarith
  obtain ⟨n,⟨⟨⟨⟨hn,hs⟩,hs'⟩,hl⟩,ht₁⟩,ht₂⟩ :=
    (((((eventually_ge_atTop N).and h₁).and h₂).and (Reservoir.room hw ht)).and
      ((tails D t d).eventually_lt_const ht₀)).and ((tails D t d').eventually_lt_const ht₀) |>.exists
  obtain ⟨ι,hι,hι',M,_,w⟩ := hF n hn
  obtain ⟨f,hf⟩ := Window.fit w.mesh w.disk w.belt w.margin h.unit ((hs' 0).atoms n le_rfl) (hA n)
  choose g hg using fun k => Window.fit w.mesh w.disk w.belt w.margin (h.units k)
    ((hs k).atoms n le_rfl) (hA n)
  have hlim := fixed m.net m.circles hr m.scale h hΩ hb.inside hl hf hg
  have h₄ := (hs' 0).tail m he hD
    (fun l h' => hv h.unit l (hn.trans h') ((hs' 0).atoms l h'))
    (a := Window.read u (step t n) E₁ M f) ⟨ι,hι,hι',M,f,hf,rfl⟩
  rw [one_mul] at h₄
  filter_upwards [Metric.tendsto_nhds.mp hlim _ ht₀] with k hk
  have h₅ := (hs k).tail m he hD
    (fun l h' => hv (h.units k) l (hn.trans h') ((hs k).atoms l h'))
    (a := Window.read u (step t n) E₁ M (g k)) ⟨ι,hι,hι',M,g k,hg k,rfl⟩
  rw [one_mul] at h₅
  rw [Real.dist_eq] at hk ⊢
  rw [abs_lt]
  constructor <;> linarith only [abs_le.mp h₄,abs_le.mp h₅,abs_lt.mp hk,ht₁,ht₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage
end
