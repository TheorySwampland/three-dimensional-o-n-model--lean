module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Slit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Edge
import Mathlib.Tactic.Linarith

/-! Convergence on each singleton pair on a fixed chart. -/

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

open Cap.Window (Measurement)
open Refined.Valuation (Cut four observed)
variable {f : Finset (Finset ι) → ℝ} {g : ℕ → Finset (Finset ι) → ℝ} {a : ℝ}
    {U : Finset (Finset ι)} {i j : Finset ι}

theorem atom (m : Seamless M₀) (hc : Corner.Circles G) (hr : Read.Dyadic.Regional G)
    (hs : 0 < s) (h : Stream B G.vacuum X x C)
    (hB : ∀ p ∈ T, W (ball p (2*(a/8))) ≤ B)
    (w : Measurement W x G.vacuum u a V T D f)
    (ht : Cut (wide u a D) (· ⊆ index (envelope u) D T) U {i} {j}) :
    let J := algebra W (envelope u) D
    Charge (J U) (J (U ∪ {j})) (J {i}) X x := by
  let J := algebra W (envelope u) D
  rcases (tile (envelope u) D i).eq_empty_or_nonempty with hu|⟨c,hh⟩
  · have hl : J {i} = J ∅ := by
      unfold J
      rw [algebra,pack_single,hu,algebra]
      simp [Cell.pack]
    apply Charge.empty h
    intro y hy
    change chargeAt y (J U) (J (U ∪ {j})) (J {i}) = 0
    rw [hl,← observed,w.chart.partition.empty hy ht.right]
  have hi : i ∈ index (envelope u) D T := ht.valid (Finset.mem_union.mpr
    (.inl (Finset.mem_union.mpr (.inr (Finset.mem_singleton_self i)))))
  have hd : 0 < a/8 := div_pos w.step (by norm_num)
  obtain ⟨N,hn,hg⟩ := Transverse.geometry w.chart (Circles.ball 0 (Cell.chart_pos w.ratio))
    w.circles hd w.tiles (U := U) (i := i) (j := j)
    ⟨trivial,ht.left,ht.right,fun _ h₁ _ h₂ => (ht.apart _ h₁ _ h₂).shrink hd⟩ hh
  have hm (l : Finset ι) : algebra W (envelope u) D {l} = W (tile (envelope u) D l) :=
    by rw [algebra,pack_single]
  dsimp only
  rw [w.chart.partition.union,← hn,hm,hm]
  exact scaled m hc hr hs hg hd (h.mono (hB _ (w.belt.piece hi hh)))

theorem fixed (m : Seamless M₀) (hc : Corner.Circles G) (hr : Read.Dyadic.Regional G)
    (hs : 0 < s) (h : Stream B G.vacuum X x C) (hΩ : ‖G.vacuum‖ = 1)
    (hi : W (envelope u) ≤ B) (hB : ∀ p ∈ T, W (ball p (2*(a/8))) ≤ B)
    (w : Measurement W x G.vacuum u a V T D f)
    (w' : ∀ n, Measurement W (X n) G.vacuum u a V T D (g n)) :
    Tendsto (fun n => Window.read u a V D (g n)) atTop (𝓝 (Window.read u a V D f)) := by
  have hd : Valuation.Separation (wide u a D) (fun _ _ => False) :=
    ⟨fun h => h.1,fun h => Cell.apart.flip h,fun h => h.elim,fun h => h.elim⟩
  refine edge_limit _ hd ?_ w.far w.support (fun n => (w' n).support) _
  intro U i j ht
  have h₁ := (atom m hc hr hs h hB w ht).limit
  let J := algebra W (envelope u) D
  have h₂ (S : Finset (Finset ι)) : J S ≤ B := by
    refine le_trans (w.tested.base.mono (Finset.subset_univ S)) ?_
    rwa [w.chart.full]
  have hv S := h.relative hΩ (h₂ S)
  have he := (w.tested.reads ht).1
  rw [Parity.Represents] at he
  rw [he]
  have hu := (h₁.sub_const (observed J G.vacuum U {i} {j}).toReal).add
    ((((hv (U ∪ {i})).add (hv (U ∪ {j}))).sub (hv U)).sub (hv (U ∪ {i} ∪ {j})))
  exact hu.congr fun n => ((w' n).tested.reads ht).1.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage
end
