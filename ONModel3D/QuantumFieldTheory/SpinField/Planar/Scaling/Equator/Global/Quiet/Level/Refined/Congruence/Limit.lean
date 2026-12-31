module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Comparison
import Mathlib.Tactic.Linarith

/-! A pointwise statement for an arbitrary pair of aligned
phases. The phases used in different orientations need not be
coordinated in advance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Set Filter
open Refined.Cell (envelope)
open Refined.Dyadic (step)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped Topology Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {x : H} {φ : ℂ → ℂ} {F : Pencil}
    {A E E' : Set ℂ} {t u d d' : ℝ} {U : Motion H}

local notation "P" => placed (planeNet G.net) t

namespace Scene

variable (h : Scene G x t u)
include h

theorem converge (hd : d ∈ Ioo (1:ℝ) 2) (he : Cap.Window u E) (ha : Cap.Select.Aligned u d E)
    {v : ℕ → ℝ} (hv : Surface.Sequence P x G.vacuum u (step d) E v) :
    Tendsto v atTop (𝓝 (Surface.one P x G.vacuum u (step d) E)) := by
  obtain ⟨K,hk,hs⟩ := ha
  exact Cap.converge h.state he (Dyadic.budget h.decay (zero_lt_one.trans hd.1) h.ratio hk hs) hv

theorem equal (he : Cap.Window u E) (he' : Cap.Window u E')
    (hd : d ∈ Ioo (1:ℝ) 2) (hd' : d' ∈ Ioo (1:ℝ) 2)
    (ha : Cap.Select.Aligned u d E) (ha' : Cap.Select.Aligned u d' E')
    {η : ℕ → ℝ} (ht : Tendsto η atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, ∃ v w, Surface.Sample P x G.vacuum u (step d n) E v ∧
        Surface.Sample P x G.vacuum u (step d' n) E' w ∧ |v-w| ≤ η n) :
    Surface.one P x G.vacuum u (step d) E = Surface.one P x G.vacuum u (step d') E' := by
  let good (n : ℕ) (v w : ℝ) := Surface.Sample P x G.vacuum u (step d n) E v ∧
      Surface.Sample P x G.vacuum u (step d' n) E' w ∧ |v-w| ≤ η n
  have hp (n : ℕ) : ∃ v w, (∃ a b, good n a b) → good n v w := by
    by_cases hm : ∃ a b, good n a b
    · obtain ⟨a,b,hv⟩ := hm
      exact ⟨a,b,fun _ => hv⟩
    exact ⟨0,0,fun h => (hm h).elim⟩
  choose v w hw using hp
  have hv : ∀ᶠ n in atTop, good n (v n) (w n) := hb.mono fun n hn => hw n hn
  have h₁ := h.converge hd he ha (v := v) (hv.mono fun _ h => h.1)
  have h₂ := h.converge hd' he' ha' (v := w) (hv.mono fun _ h => h.2.1)
  have hz : Tendsto (fun n => |v n-w n|) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ => abs_nonneg _) (hv.mono fun _ h => h.2.2) ht
  exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique (h₁.sub h₂).abs hz))

theorem rotate (m : Transport P x G.vacuum φ A U) (e : Enclosed P x G.vacuum u A E)
    (e' : Enclosed P x G.vacuum u (φ '' A) (φ '' E)) (g : Ruler (envelope u) φ F)
    (hd : d ∈ Ioo (1:ℝ) 2) (hd' : d' ∈ Ioo (1:ℝ) 2)
    (ha : Cap.Select.Aligned u d E) (ha' : Cap.Select.Aligned u d' (φ '' E)) :
    Surface.one P x G.vacuum u (step d) E - Corner.Mix.reading (P E) x G.vacuum =
      Surface.one P x G.vacuum u (step d') (φ '' E) -
        Corner.Mix.reading (P (φ '' E)) x G.vacuum := by
  obtain ⟨η,ht,hb⟩ := h.compare m e e' g hd hd' ha ha'
  rw [h.equal e.target e'.target hd hd' ha ha' ht hb,m.read E e.sub e.target.open_set,
    Corner.Shape.reading_fixed U m.state m.vacuum]

end Scene
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
