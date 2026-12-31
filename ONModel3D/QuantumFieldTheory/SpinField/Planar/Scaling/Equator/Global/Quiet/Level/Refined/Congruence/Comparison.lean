module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Scene
import Mathlib.Tactic.Linarith

/-! Install ordinary samples on both sides for each sufficiently
fine scale and bound their difference. The intermediate, matched
grid is not part of either dyadic sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Set Filter
open Refined.Cell (envelope)
open Refined.Dyadic (step Original Spaced)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {x : H} {φ : ℂ → ℂ} {F : Pencil}
    {K K' : Finset (ℂ × ℝ)} {A E : Set ℂ} {t u R a a' b s η η' d d' : ℝ}
    {U : Motion H}

local notation "P" => placed (planeNet G.net) t

namespace Scene

variable (h : Scene G x t u) (m : Transport (placed (planeNet G.net) t) x G.vacuum φ A U)
    (e : Enclosed (placed (planeNet G.net) t) x G.vacuum u A E)
    (e' : Enclosed (placed (planeNet G.net) t) x G.vacuum u (φ '' A) (φ '' E))
    (g : Ruler (envelope u) φ F)

include h m e e' g

theorem pair (hk : Original (envelope u) E K) (hk' : Original (envelope u) (φ '' E) K')
    (hs : Scale K F a b s R) (hs' : Scale K' straight a' b s R)
    (hp : Priced P x G.vacuum K E s R η) (hp' : Priced P x G.vacuum K' (φ '' E) s R η') :
    ∃ v w, Surface.Sample P x G.vacuum u a E v ∧
      Surface.Sample P x G.vacuum u a' (φ '' E) w ∧ |v-w| ≤ η+η' := by
  obtain ⟨v,hv⟩ := h.install e g hk hs hp
  obtain ⟨w,hw⟩ := h.install e' (straight_rule h.ratio) hk' hs' hp'
  have he := m.transfer h.ratio v w g.toCoordinate (hs.pos.trans_le hs.second.1)
    (by linarith only [hs.first.2,hs.second.1]) (by linarith only [hs'.first.2,hs.second.1]) e.sub
  rw [he] at hv
  refine ⟨_,_,v.sample,w.sample,?_⟩
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hv,abs_le.mp hw]

theorem compare (hd : d ∈ Ioo (1:ℝ) 2) (hd' : d' ∈ Ioo (1:ℝ) 2)
    (ha : Cap.Select.Aligned u d E) (ha' : Cap.Select.Aligned u d' (φ '' E)) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∃ v w, Surface.Sample P x G.vacuum u (step d n) E v ∧
        Surface.Sample P x G.vacuum u (step d' n) (φ '' E) w ∧ |v-w| ≤ η n := by
  obtain ⟨K,hk,hk₀⟩ := ha
  obtain ⟨K',hk',hk₀'⟩ := ha'
  obtain ⟨R,_,hb⟩ := Dyadic.bounded (K ∪ K')
  let L := max 24 R
  have hl : 24 ≤ L := le_max_left ..
  have hu (i) (hi : i ∈ K ∪ K') : ‖i.1‖ ≤ L ∧ i.2 ≤ L :=
    ⟨(hb i hi).1.trans (le_max_right ..),(hb i hi).2.trans (le_max_right ..)⟩
  have hx := offset (K := K) (K' := K') g (straight_rule h.ratio) hl
    (fun i hi => hu i (Finset.mem_union.mpr (.inl hi)))
    (fun i hi => hu i (Finset.mem_union.mpr (.inr hi)))
  obtain ⟨p,ht,hp⟩ := prices h.decay e.target.circles K hl
  obtain ⟨q,ht',hq⟩ := prices h.decay e'.target.circles K' hl
  have hs := Dyadic.tends one_pos
  refine ⟨fun n => p (step 1 n)+q (step 1 n),by
    have hh := (ht.comp hs).add (ht'.comp hs)
    rw [add_zero] at hh
    exact hh,?_⟩
  filter_upwards [hs.eventually hx,hs.eventually hp,hs.eventually hq,spaced hk₀,spaced hk₀']
    with n hn hp hq h₁ h₂
  obtain ⟨b,hb,hb'⟩ := hn _ (normalized hd n) _ (normalized hd' n) h₁ h₂
  exact h.pair m e e' g hk hk' hb hb' hp hq

end Scene
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
end
