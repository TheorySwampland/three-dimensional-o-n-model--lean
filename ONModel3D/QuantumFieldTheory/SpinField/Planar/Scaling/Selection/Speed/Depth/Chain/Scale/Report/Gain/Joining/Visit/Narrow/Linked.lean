module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Control

/-! Pass to a finer visit without changing either track, the update
channel or the sampling rule for any local improvement. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

open Filter Reference Chain.Scale.Report

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b m : ℕ} {K : Channel b A} {u : Letters A}
    {l g : Filter ℕ} {w : ℕ → ℝ} {D : Detector A X} {κ : ℝ}
    {p z : ℕ → ℤ → Letters A}

theorem Chain.Scale.Report.Track.filter_mono (h : Track g w K u z κ) (hl : l ≤ g) :
    Track l w K u z κ :=
  ⟨h.floor,fun C B x => (h.limit C B x).mono_left (comap_mono hl),
    fun C => (h.push C).filter_mono (comap_mono hl)⟩

namespace Radial.Magnetic.Actual

theorem Linked.filter_mono (h : Linked g w m K u κ D p z) (hl : l ≤ g) :
    Linked l w m K u κ D p z := by
  have hs (L : ℝ) : Gain.sample l w m L ≤ Gain.sample g w m L :=
    inf_le_inf (Filter.prod_mono (comap_mono hl) le_rfl) le_rfl
  refine ⟨h.target.filter_mono hl,h.source.filter_mono hl,h.lower,h.floor,
    ⟨h.speed.pos.filter_mono hl,h.speed.zero.mono_left hl⟩,h.depth,?_,?_⟩
  · obtain ⟨τ,hτ,ht⟩ := h.start
    refine ⟨τ,hτ,?_⟩
    intro k hk B hB a ha
    obtain ⟨C,hC,he⟩ := ht k hk B hB a ha
    exact ⟨C,hC,fun L => (he L).filter_mono (hs L)⟩
  intro k hk B hB σ hσ γ hγ
  obtain ⟨k',hk',B',hB',he⟩ := h.improve k hk B hB σ hσ γ hγ
  refine ⟨k',hk',B',hB',?_⟩
  intro a' ha'
  obtain ⟨a,ha,hu⟩ := he a' ha'
  refine ⟨a,ha,?_⟩
  intro L N ε hε
  obtain ⟨C,hC,hf⟩ := hu L N ε hε
  exact ⟨C,hC,hf.filter_mono (hs L)⟩

end Radial.Magnetic.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
