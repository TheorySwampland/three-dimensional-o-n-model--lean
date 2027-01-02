module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Setup
import Mathlib.Tactic.Linarith

/-! Charge the change of grid against the actual rate on the source scene. The bound uses only the boundary circles of the chart, the target and the two grids. -/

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

theorem Setup.price (w : Setup M x Ω u c b δ i o a m σ) (hn : Narrow b i o)
    (hs : Clearance K c b σ a m s R) (hk : Dyadic.Original (envelope u) E K)
    (hl : Length E C) (hr : 0 ≤ r) (hc : Congruence.Budget M x Ω (K.card+1) s R r) :
    |w.value - w.alternate| * s ≤ C * Boundary.multiplier 100 100 * r := by
  have h := w.fixture
  have ht := h.belt
  have h₀ := hs.first.2
  have ha := h.mesh.step
  have hm := hs.pos.trans_le hs.second.1
  have hw : Clear b i o s := by
    constructor <;> linarith only [h.scale,h.pair.left.1,h.pair.right.1,ha,hs.first.1]
  let L := support K c b σ a m
  have hK : ∀ i ∈ K, i ∈ L := fun _ h => .inl (.inl h)
  have hv : Drawn L K.card (envelope u) :=
    ⟨K,le_rfl,hK,subset_union_left.trans hk.2⟩
  have hd : Drawn L (K.card+1) E :=
    ⟨K,Nat.le_succ _,hK,subset_union_right.trans hk.2⟩
  have hv' : Drawn L (K.card+1) (envelope u) :=
    ⟨K,Nat.le_succ _,hK,subset_union_left.trans hk.2⟩
  have hp := original h.mesh.ratio w.D a
  have h₁ := (straight_rule h.mesh.ratio).lines ha hp h.mesh.radial hv
    (show drawnAt straight a ⊆ L from fun _ h => .inl (.inr h))
  have h₂ := lines hn.positive hn.small hm w.rays hv (show drawn c b σ m ⊆ L from subset_union_right)
  have h₃ := hp.footprint hs.pos hs.first.1 hs.first.2
  have h₄ := footprint hn ht hs.pos hs.second σ
  have h₅ := hp.far h.mesh.small_tiles ha (by linarith only [ha] : a ≤ 2*a)
  have h₆ := far hn ht h.mesh.small_tiles hm (by linarith only [h₀,hs.second.1] : a ≤ 2*m) σ
  have h₇ := (Cap.Restricted.of_tested h.mesh.tested (index (envelope u) w.D T)).trim
  have h₈ := h₃.mono (Y := index (envelope u) w.D T) alive
  have hg := localized hc hs.separated hs.first.1 h.mesh.ratio h.mesh.chart h₇
    h.mesh.small_tiles h₀ h.disk (first_active h.disk hw h₃) hv' hd h₈ h₆ h₁ h₂
  have hg' := localized hc hs.separated hs.first.1 h.mesh.ratio h.mesh.chart h₇
    h.mesh.small_tiles h₀ h.disk (second_active hn h.disk ht hs.pos hs.second hw σ)
    hv' hd h₄ (fun l j he _ _ => h₅ l j he) h₂ h₁
  exact h₈.compare h₄ (by linarith only [hs.small]) h.disk.opened
    (fun l hl => h.disk.mem (anchor_mem (mem_live.mp (alive hl)))) hl
    (ignores_restrict _ _) hr hg hg'

theorem install [TopologicalSpace.SeparableSpace H] (h : Scene G x t u)
    (g : Pair P u c b δ i o) (hn : Narrow b i o) (hd : 2*a ≤ δ)
    (hk : Dyadic.Original (envelope u) E K) (hs : Clearance K c b σ a m s R)
    (hp : Priced P x G.vacuum K E s R η) :
    ∃ w : Setup P x G.vacuum u c b δ i o a m σ, |w.value - w.alternate| ≤ η := by
  obtain ⟨C,r,hl,hr,hc,he⟩ := hp
  obtain ⟨w⟩ := build h g hn (hs.pos.trans_le hs.first.1) hd (hs.pos.trans_le hs.second.1) σ
  exact ⟨w,(mul_le_mul_iff_left₀ hs.pos).mp ((w.price hn hs hk hl hr hc).trans_eq he)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
