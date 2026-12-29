module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Attainable
public import UniqueCFT.Entropy.Kosaki.GermSup

/-! Strongly recoverable events generate a record. For intersections,
take the positive part of the sum of two recovered indicators minus one.
This commutes with pullback and is continuous in the square norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact

open Filter MeasureTheory Set Submodule Transport
open UniqueCFT.Entropy.Kosaki (lpMeas_le_of_pi)
open scoped Topology

variable {Ξ Ω : Type*} {L : MeasurableSpace Ω} [mΞ : MeasurableSpace Ξ] [m : MeasurableSpace Ω]
    {ρ : Measure Ξ} {ν : Measure Ω} {G : Ξ → Ω} {D : ℕ → MeasurableSpace Ξ}
    (hG : MeasurePreserving G ρ ν) (hD : ∀ n, D n ≤ mΞ)

abbrev reached (hG : MeasurePreserving G ρ ν) (hD : ∀ n, D n ≤ mΞ) :=
  attainable (embed hG) (fun n => record ρ (hD n))

theorem local_part {c : NNReal} {g : ℝ → ℝ} (hg : LipschitzWith c g) (hg0 : g 0 = 0)
    {x : Lp ℝ 2 ν} (hx : x ∈ reached hG hD) :
    hg.compLp hg0 x ∈ reached hG hD := by
  obtain ⟨u,hu,ht⟩ := hx
  refine ⟨fun n => hg.compLp hg0 (u n),?_,?_⟩
  · intro n
    obtain ⟨w,hw,he⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp (hu n)
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      ⟨g ∘ w,hg.continuous.comp_stronglyMeasurable hw,
        (hg.coeFn_compLp hg0 (u n)).trans (he.fun_comp g)⟩
  have he : embed hG (hg.compLp hg0 x) = hg.compLp hg0 (embed hG x) := by
    apply Lp.ext
    exact (embedded hG (hg.coeFn_compLp hg0 x)).trans
      ((hg.coeFn_compLp hg0 (embed hG x)).trans
        ((Lp.coeFn_compMeasurePreserving x hG).fun_comp g)).symm
  rw [he]
  exact (hg.continuous_compLp hg0).continuousAt.tendsto.comp ht

variable [IsFiniteMeasure ν]

abbrev event (ν : Measure Ω) [IsFiniteMeasure ν] {s : Set Ω} (hs : MeasurableSet s) :=
  indicatorConstLp 2 hs (measure_ne_top ν s) (1 : ℝ)

def events (hG : MeasurePreserving G ρ ν) (hD : ∀ n, D n ≤ mΞ) : Set (Set Ω) :=
  {s | ∃ hs : MeasurableSet s, event ν hs ∈ reached hG hD}

theorem univ_mem : univ ∈ events hG hD := by
  refine ⟨MeasurableSet.univ,fun _ => embed hG (event ν MeasurableSet.univ),?_,
    tendsto_const_nhds⟩
  intro n
  refine mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨fun _ => 1,stronglyMeasurable_const,?_⟩
  exact (embedded hG (show ⇑(event ν MeasurableSet.univ) =ᵐ[ν] _ from
    indicatorConstLp_coeFn)).trans (Eventually.of_forall fun ξ => by simp)

theorem pi : IsPiSystem (events hG hD) := by
  rintro s ⟨hs,hx⟩ t ⟨ht,hy⟩ _
  have hu := univ_mem hG hD
  obtain ⟨_,hz⟩ := hu
  let f := event ν hs + event ν ht
  let g := f - event ν MeasurableSet.univ
  have hp : LipschitzWith 1 (fun a : ℝ => max 0 a) := LipschitzWith.id.const_max 0
  have h0 : max 0 (0 : ℝ) = 0 := max_self _
  have he : hp.compLp h0 g = event ν (hs.inter ht) := by
    apply Lp.ext
    have ha : ∀ {s : Set Ω} (hs : MeasurableSet s),
        ⇑(event ν hs) =ᵐ[ν] s.indicator (fun _ => (1:ℝ)) :=
      fun _ => indicatorConstLp_coeFn
    filter_upwards [hp.coeFn_compLp h0 g,Lp.coeFn_sub f (event ν MeasurableSet.univ),
      Lp.coeFn_add (event ν hs) (event ν ht),ha hs,ha ht,ha MeasurableSet.univ,
      ha (hs.inter ht)] with ω h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [h₁,Function.comp_apply,h₂,Pi.sub_apply,h₃,Pi.add_apply,h₄,h₅,h₆,h₇]
    by_cases a : ω ∈ s <;> by_cases b : ω ∈ t <;> norm_num [Set.indicator,a,b]
  refine ⟨hs.inter ht,?_⟩
  rw [← he]
  exact local_part hG hD hp h0 ((reached hG hD).sub_mem ((reached hG hD).add_mem hx hy) hz)

@[instance_reducible] def visible (hG : MeasurePreserving G ρ ν) (hD : ∀ n, D n ≤ mΞ) :=
  MeasurableSpace.generateFrom (events hG hD)

theorem visible_le : visible hG hD ≤ m :=
  MeasurableSpace.generateFrom_le fun _ h => h.choose

theorem visible_reached : lpMeas ℝ ℝ (visible hG hD) 2 ν ≤ reached hG hD := by
  let : CompleteSpace ↥(reached hG hD) :=
    (attainable_closed (embed hG) (fun n => record ρ (hD n))).completeSpace_coe
  refine lpMeas_le_of_pi (visible_le hG hD) rfl (pi hG hD) (univ_mem hG hD) ?_
  rintro s ⟨hs,h⟩ _
  exact h

theorem visible_of_events (hl : L ≤ m)
    (h : ∀ s : Set Ω, ∀ hs : MeasurableSet[L] s, event ν (hl s hs) ∈ reached hG hD) :
    L ≤ visible hG hD :=
  fun s hs => MeasurableSpace.measurableSet_generateFrom
    (show s ∈ events hG hD from ⟨hl s hs,h s hs⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact
end
