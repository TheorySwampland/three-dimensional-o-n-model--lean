module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Limit
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-! Both charts measure the same cap after moving the test. Each uses its own chart of the surrounding ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer

open Set Metric Filter
open Refined.Cell (envelope)
open Refined.Dyadic (step)
open Refined.Congruence (Transport Scene Pencil Ruler Setup Scale Priced constant prices normalized
  spaced offset)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    {φ ψ : ℂ → ℂ} {F F' : Pencil} {A E : Set ℂ} {s a b R u t d η η' : ℝ}
    {K : Finset (ℂ × ℝ)} {U : Motion H}

theorem Domain.buffer (e : Domain M x Ω u A E) (h : closure E ⊆ A) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Buffer A E s := by
  have hc := (isBounded_ball.subset e.small).isCompact_closure
  obtain ⟨δ,hδ,hw⟩ := hc.exists_cthickening_subset_open e.outer.open_set h
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ (by norm_num : (0:ℝ) < 36))] with s hs z hz w hd
  exact hw (mem_cthickening_of_dist_le w z _ _ (subset_closure hz) (by linarith only [hd,hs.2]))

local notation "P" => placed (planeNet G.net) t

variable [TopologicalSpace.SeparableSpace H] (h : Scene G x t u) (h' : Scene G (U x) t u)
    (m : Transport (placed (planeNet G.net) t) G.vacuum G.vacuum φ A U)
    (e : Domain (placed (planeNet G.net) t) x G.vacuum u A E)
    (e' : Domain (placed (planeNet G.net) t) (U x) G.vacuum u (φ '' A) (φ '' E))
    (g : Ruler (envelope u) (ψ ∘ φ) F) (g' : Ruler (envelope u) ψ F')
include h h' m e e' g g'

theorem pair (hk : Dyadic.Original (envelope u) E K) (hk' : Dyadic.Original (envelope u) (φ '' E) K)
    (ha : Buffer A E s) (ha' : Buffer (φ '' A) (φ '' E) s)
    (hs : Scale K F a b s R) (hs' : Scale K F' a b s R)
    (hp : Priced P x G.vacuum K E s R η) (hp' : Priced P (U x) G.vacuum K (φ '' E) s R η') :
    ∃ v w, Surface.Sample P x G.vacuum u a E v ∧
      Surface.Sample P (U x) G.vacuum u a (φ '' E) w ∧ |v-w| ≤ η+η' := by
  obtain ⟨v,hv⟩ := install h e ha g hk hs hp
  obtain ⟨w,hw⟩ := install h' e' ha' g' hk' hs' hp'
  have he := motion m v w g.toCoordinate g'.toCoordinate (hs.pos.trans_le hs.second.1)
    (by linarith only [hs.first.2,hs.second.1]) (by linarith only [hs'.first.2,hs.second.1])
    (ha.sub hs.pos)
  rw [he] at hv
  refine ⟨_,_,v.sample,w.sample,?_⟩
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hv,abs_le.mp hw]

theorem compare (hE : φ '' E = E) (hA : closure E ⊆ A)
    (hd : d ∈ Ioo (1:ℝ) 2) (ha : Cap.Select.Aligned u d E) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∃ v w, Surface.Sample P x G.vacuum u (step d n) E v ∧
        Surface.Sample P (U x) G.vacuum u (step d n) E w ∧ |v-w| ≤ η n := by
  obtain ⟨K,hk,hk₀⟩ := ha
  obtain ⟨R,_,hb⟩ := Dyadic.bounded K
  let L := max 24 R
  have hl : 24 ≤ L := le_max_left ..
  have hu (i) (hi : i ∈ K) : ‖i.1‖ ≤ L ∧ i.2 ≤ L :=
    ⟨(hb i hi).1.trans (le_max_right ..),(hb i hi).2.trans (le_max_right ..)⟩
  have hx := offset g g' hl hu hu
  obtain ⟨p,ht,hp⟩ := prices h.decay e.target.circles K hl
  obtain ⟨q,ht',hq⟩ := prices h'.decay e'.target.circles K hl
  have hs := Dyadic.tends one_pos
  have hv := e.buffer hA
  have hw := e'.buffer (by
    rw [m.chart.closed _ (subset_closure.trans (hA.trans (subset_closure.trans m.room)))]
    exact image_mono hA)
  refine ⟨fun n => p (step 1 n)+q (step 1 n),by
    have hh := (ht.comp hs).add (ht'.comp hs)
    rw [add_zero] at hh
    exact hh,?_⟩
  filter_upwards [hs.eventually hx,hs.eventually hp,hs.eventually hq,spaced hk₀,
    hs.eventually hv,hs.eventually hw] with n hn hp hq h₁ hv hw
  obtain ⟨b,hb,hb'⟩ := hn _ (normalized hd n) _ (normalized hd n) h₁ h₁
  have hh := pair h h' m e e' g g' hk (by rwa [hE]) hv hw hb hb' hp hq
  rwa [hE] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer
end
