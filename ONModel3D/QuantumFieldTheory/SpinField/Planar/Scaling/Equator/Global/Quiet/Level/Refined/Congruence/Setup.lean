module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Price
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Resolve the two marked regions, the original distance strips
and an auxiliary system simultaneously. This yields an ordinary
sample at the original spacing and a second edge on the same cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Set Metric
open Refined.Cell (tile anchor anchor_mem envelope Resolves index sheets wide)
open Refined.Valuation (edge)
open Refined.Refinement (Length restrict ignores_restrict mem_live)
open Refined.Section (Axis)
open Refined.Cap (alive)
open Refined.Reading (axisCenter)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {φ : ℂ → ℂ} {F : Pencil} {A E : Set ℂ} {s a b R u t C r : ℝ}
    {K : Finset (ℂ × ℝ)}

structure Setup (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (u a b : ℝ) (φ : ℂ → ℂ)
    (A E : Set ℂ) where
  ι : Type
  [finite : Fintype ι]
  [dec : DecidableEq ι]
  D : ι → Set ℂ
  f : Finset (Finset ι) → ℝ
  mesh : Cap.Partition M x Ω u a D f
  frame : Resolves (envelope u) D A
  target : Resolves (envelope u) D E
  rays : Rays (envelope u) D φ b

attribute [instance] Setup.finite Setup.dec

theorem build [TopologicalSpace.SeparableSpace H] (h : Surface.State G x t) (hv : ‖G.vacuum‖ = 1)
    (hu : u ∈ Ioo (1:ℝ) 2) (hx : ‖x‖ = 1) (ho : Reading.Ordinary (placed (planeNet G.net) t) x G.vacuum u)
    (ha : 0 < a) (hl : 24*a ≤ 1) (hb : 0 < b) (g : Ruler (envelope u) φ F)
    (hA : Cap.Window u A) (hE : Cap.Window u E) :
    Nonempty (Setup (placed (planeNet G.net) t) x G.vacuum u a b φ A E) := by
  let D : (Fin 2 ⊕ LevelIndex b) → Set ℂ := Sum.elim ![A,E]
    (fun j => disk (envelope u) φ b (axisCenter j.1) j.2.val)
  have hd : ∀ i, Cap.Window u (D i) := by
    rintro (i|⟨i,j⟩)
    · fin_cases i
      · exact hA
      exact hE
    apply g.window hu hb
    fin_cases i <;> simp [axisCenter,Axis]
  have hn := h.net.placed h.scale
  have hc : Cell.Chart (placed (planeNet G.net) t) (envelope u) D :=
    ⟨hn,isOpen_ball,isBounded_ball,fun i => (hd i).open_set,fun i => (hd i).inside,
      fun i => (hd i).circles.seam hn isClosed_frontier⟩
  obtain ⟨P,f,m⟩ := Cap.build h hv hu hx ho ha hl hc (fun i => (hd i).circles)
  refine ⟨⟨Reading.Labels 1 a P ⊕ (Fin 2 ⊕ LevelIndex b),
    Sum.elim (Reading.overlay 1 u a P) D,f,m,m.chart.resolves (.inr (.inl 0)),
    m.chart.resolves (.inr (.inl 1)),?_⟩⟩
  intro c hh k
  by_cases hk : (k:ℝ)*b ≤ 12
  · obtain ⟨j,rfl⟩ := Section.axis_index hh
    have hi : k ≤ ⌊12/b⌋₊ := Nat.le_floor ((le_div_iff₀ hb).mpr hk)
    exact m.chart.resolves (.inr (.inr (j,⟨k,Nat.lt_succ_of_le hi⟩)))
  rw [large g.toCoordinate hh (lt_of_not_ge hk)]
  exact (Section.full m.chart.open_base _).resolves

namespace Setup

variable (w : Setup M x Ω u a b φ A E)

def value := Reading.value M x Ω u a w.D w.f E

def alternate :=
  edge ((grid u b w.D φ).energy (restrict (index (envelope u) w.D A) w.f))
    (index (envelope u) w.D E) / 2

theorem sample : Surface.Sample M x Ω u a E w.value := w.mesh.sample w.target

theorem price [TopologicalSpace.SeparableSpace H] (g : Ruler (envelope u) φ F)
    (hs : Scale K F a b s R) (hk : Dyadic.Original (envelope u) E K)
    (hA : ball 0 (5/2) ⊆ A) (hE : E ⊆ ball 0 2)
    (he : ExactWindow M u A E) (hi : Reading.Inside M A x Ω E)
    (hl : Length E C) (hr : 0 ≤ r) (hc : Budget M x Ω (K.card+1) s R r) :
    |w.value - (constant M x Ω A E + w.alternate)| * s ≤ C * Boundary.multiplier 100 100 * r := by
  have hh := hs.small
  have ha := w.mesh.step
  have hb := hs.pos.trans_le hs.second.1
  have h₀ := hs.first.2
  let L := list K F a b
  have hK : ∀ i ∈ K, i ∈ L := fun _ h => .inl (.inl h)
  have hv : Drawn L K.card (envelope u) :=
    ⟨K,le_rfl,hK,subset_union_left.trans hk.2⟩
  have hd : Drawn L (K.card+1) E :=
    ⟨K,Nat.le_succ _,hK,subset_union_right.trans hk.2⟩
  have hv' : Drawn L (K.card+1) (envelope u) :=
    ⟨K,Nat.le_succ _,hK,subset_union_left.trans hk.2⟩
  have hp := original w.mesh.ratio w.D a
  have hq := mapped g.toCoordinate w.D hb
  have h₁ := (straight_rule w.mesh.ratio).lines ha hp w.mesh.radial hv
    (show drawnAt straight a ⊆ L from fun _ h => .inl (.inr h))
  have h₂ := g.lines hb hq w.rays hv (show drawnAt F b ⊆ L from subset_union_right)
  have h₃ := hp.footprint hs.pos hs.first.1 hs.first.2
  have h₄ := hq.footprint hs.pos hs.second.1 hs.second.2
  have h₅ := hp.far w.mesh.small_tiles ha (by linarith only [ha] : a ≤ 2*a)
  have h₆ := hq.far w.mesh.small_tiles hb (by linarith only [h₀,hs.second.1] : a ≤ 2*b)
  have ht := (Cap.Restricted.of_tested w.mesh.tested (index (envelope u) w.D A)).trim
  have hw := hc.localized hs.separated hs.first.1 w.mesh.ratio w.mesh.chart ht
    w.mesh.small_tiles h₀ hh w.target hE hA hv' hd h₃ h₆ h₁ h₂
  have hw' := hc.localized hs.separated hs.first.1 w.mesh.ratio w.mesh.chart ht
    w.mesh.small_tiles h₀ hh w.target hE hA hv' hd h₄ h₅ h₂ h₁
  rw [value,he.value w.mesh.toMesh w.frame w.target hA hE (by linarith only [hh,h₀]) hi,
    add_sub_add_left_eq_sub]
  exact (h₃.mono (Y := index (envelope u) w.D A) alive).compare (h₄.mono alive) (by linarith only [hh]) w.target.opened
    (fun i hi => w.target.mem (anchor_mem (mem_live.mp (alive hi)))) hl
    (ignores_restrict _ _) hr hw hw'

end Setup
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
end
