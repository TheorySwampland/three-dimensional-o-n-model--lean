module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Similar.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Similar.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Similar.Offset
import Mathlib.Tactic.Linarith

/-! Use fixed shifts of the two dyadic schedules to price the discrepancy at every sufficiently late pair of scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar

open Set Metric Filter
open Cap.Window (ring)
open Swap (Narrow Clearance)
open Refined.Congruence (Scene Priced spaced prices)
open Refined.Dyadic (step)
open Refined.Cell (envelope)
open Refined.Transverse (Circles)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {U : Motion H}
    {s s' u α b δ δ' i o a a' m r R R' η η' t t' : ℝ} {c : ℂ}
    {K K' : Finset (ℂ × ℝ)} {j k : ℕ}

local notation "T" => ring c i o
local notation "T'" => ring 0 (α*i) (α*o)
local notation "E" => ball c b
local notation "E'" => ball 0 (α*b)
local notation "P" => placed (planeNet G.net) s
local notation "P'" => placed (planeNet G.net) s'

variable [TopologicalSpace.SeparableSpace H]
    (h : Scene G x s u) (h' : Scene G (U x) s' u)
    (g : Pair (placed (planeNet G.net) s) u c b δ i o)
    (g' : Pair (placed (planeNet G.net) s') u 0 (α*b) δ' (α*i) (α*o))
    (hn : Narrow b i o) (hU : U G.vacuum = G.vacuum) (hα : 0 < α)
    (hc : ∀ A, IsOpen A → Bornology.IsBounded A →
      conjugate U (placed (planeNet G.net) s A) =
        placed (planeNet G.net) s' ((fun z => α • (z-c)) '' A))


variable (hd : t ∈ Ioo (1:ℝ) 2) (hd' : t' ∈ Ioo (1:ℝ) 2)
    (ha : Select.Aligned u t (ball c b)) (ha' : Select.Aligned u t' (ball 0 (α*b)))

theorem bounds (K : Finset (ℂ × ℝ)) :
    ∃ L : ℝ, 24 ≤ L ∧ ∀ i ∈ K, ‖i.1‖ ≤ L ∧ i.2 ≤ L := by
  obtain ⟨R,_,hb⟩ := Dyadic.bounded K
  exact ⟨max 24 R,le_max_left ..,fun i hi =>
    ⟨(hb i hi).1.trans (le_max_right ..),(hb i hi).2.trans (le_max_right ..)⟩⟩

theorem small (ht : 0 < t) (hδ : 0 < δ) (j : ℕ) :
    ∀ᶠ n in atTop, 2*step t (n+j) ≤ δ := by
  have he := ((Dyadic.tends ht).mono_right nhdsWithin_le_nhds).eventually_lt_const (half_pos hδ)
  filter_upwards [(tendsto_add_atTop_nat j).eventually he] with n hn
  linarith only [hn]

include h h' g g' hn hU hα hc hd hd' ha ha'

theorem compare :
    ∃ (j k : ℕ) (η : ℕ → ℝ), Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∃ v w, Window.Sample P x G.vacuum u (step t (n+j)) E T v ∧
        Window.Sample P' (U x) G.vacuum u (step t' (n+k)) E' T' w ∧ |v-w| ≤ η n := by
  obtain ⟨K,hk,h₀⟩ := ha
  obtain ⟨K',hk',h₀'⟩ := ha'
  obtain ⟨R,hR,hr⟩ := bounds K
  obtain ⟨R',hR',hr'⟩ := bounds K'
  have hc₀ : ‖c‖ ≤ 2 := by
    rw [← dist_zero_right]
    linarith only [g.target.room,hn.positive]
  have hu : α*b < 2 := by simpa using g'.target.room
  have hx := offset hn.positive hn.small hc₀ hα hu hR hr hR' hr'
  obtain ⟨p,ht,hp⟩ := prices h.decay (Circles.ball c hn.positive) K hR
  obtain ⟨p',ht',hp'⟩ := prices h'.decay (Circles.ball 0 (mul_pos hα hn.positive)) K' hR'
  have h₁ := zero_lt_one.trans hd.1
  have h₂ := zero_lt_one.trans hd'.1
  obtain ⟨q,hq,j,k,hf⟩ := phase hα h₁ h₂
  have hs := Dyadic.tends hq
  have hs' : Tendsto (fun n => α*step q n) atTop (𝓝[>] 0) := by
    rw [show (fun n => α*step q n) = step (α*q) by
      funext n
      rw [step,step,mul_div_assoc]]
    exact Dyadic.tends (mul_pos hα hq)
  refine ⟨j,k,fun n => p (step q n)+p' (α*step q n),by
    have hh := (ht.comp hs).add (ht'.comp hs')
    rw [add_zero] at hh
    exact hh,?_⟩
  filter_upwards [hs.eventually hx,hs.eventually hp,hs'.eventually hp',
    (tendsto_add_atTop_nat j).eventually (spaced h₀),
    (tendsto_add_atTop_nat k).eventually (spaced h₀'),small h₁ g.step j,small h₂ g'.step k]
    with n hh hv hw h₃ h₄ h₅ h₆
  obtain ⟨m,hm,hm'⟩ := hh _ (hf n).1 h₃ _ (hf n).2 h₄
  exact pair h h' g g' hn hU hα hc hk hk' h₅ h₆ hm hm' hv hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar
end
