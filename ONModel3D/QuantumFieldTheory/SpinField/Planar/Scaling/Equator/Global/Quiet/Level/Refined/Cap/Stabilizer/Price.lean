module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Buffer
import Mathlib.Tactic.Linarith

/-! Estimate both grids in one collar. Its width is fixed before choosing the step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer

open Set Metric
open Refined.Cell (index anchor_mem envelope)
open Refined.Refinement (Length ignores_restrict mem_live)
open Refined.Congruence (Setup Ruler Scale ExactWindow constant Pencil Drawn Budget mapped original
  list drawnAt straight straight_rule Scene Priced)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {φ : ℂ → ℂ} {F : Pencil} {A E : Set ℂ} {s a b R u t C r η : ℝ}
    {K : Finset (ℂ × ℝ)}

structure Domain (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (u : ℝ) (A E : Set ℂ) : Prop where
  outer : Cap.Window u A
  target : Cap.Window u E
  small : E ⊆ ball 0 2
  exactness : ExactWindow M u A E
  inside : Reading.Inside M A x Ω E

variable [TopologicalSpace.SeparableSpace H]

theorem price (w : Setup M x Ω u a b φ A E) (g : Ruler (envelope u) φ F)
    (hs : Scale K F a b s R) (hk : Dyadic.Original (envelope u) E K)
    (hA : Buffer A E s) (e : Domain M x Ω u A E)
    (hl : Length E C) (hr : 0 ≤ r) (hc : Congruence.Budget M x Ω (K.card+1) s R r) :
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
  have hw := local_price hc hs.separated hs.first.1 w.mesh.ratio w.mesh.chart ht
    w.mesh.small_tiles h₀ w.target hA hv' hd h₃ h₆ h₁ h₂
  have hw' := local_price hc hs.separated hs.first.1 w.mesh.ratio w.mesh.chart ht
    w.mesh.small_tiles h₀ w.target hA hv' hd h₄ h₅ h₂ h₁
  rw [Setup.value,value e.exactness w.mesh.toMesh w.frame w.target hA e.small h₀ hh e.inside,
    add_sub_add_left_eq_sub]
  exact (h₃.mono (Y := index (envelope u) w.D A) alive).compare (h₄.mono alive)
    (by linarith only [hh]) w.target.opened
    (fun i hi => w.target.mem (anchor_mem (mem_live.mp (alive hi)))) hl
    (ignores_restrict _ _) hr hw hw'

local notation "P" => placed (planeNet G.net) t

theorem install (h : Scene G x t u) (e : Domain P x G.vacuum u A E)
    (hA : Buffer A E s) (g : Ruler (envelope u) φ F)
    (hk : Dyadic.Original (envelope u) E K) (hs : Scale K F a b s R)
    (hp : Priced P x G.vacuum K E s R η) :
    ∃ w : Setup P x G.vacuum u a b φ A E,
      |w.value - (constant P x G.vacuum A E + w.alternate)| ≤ η := by
  obtain ⟨C,r,hl,hr,hc,he⟩ := hp
  obtain ⟨w⟩ := Congruence.build h.state h.vacuum h.ratio h.unit h.ordinary (hs.pos.trans_le hs.first.1)
    (by linarith only [hs.first.2,hs.small,hs.pos]) (hs.pos.trans_le hs.second.1) g e.outer e.target
  exact ⟨w,(mul_le_mul_iff_left₀ hs.pos).mp ((price w g hs hk hA e hl hr hc).trans_eq he)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer
end
