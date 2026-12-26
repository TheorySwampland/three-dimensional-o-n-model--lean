module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Join.Choice
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Wide
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Zero

/-! The coarse and fine estimates for one short segment of the report protocol. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory Report Filter Terminal

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- One mixed test at a chosen mirror. Uniformity in the terminal order and
record radius includes the last order, for which the gap can vanish. -/
theorem subspace (h : Setting β ν i j) (hf : FineCoarse i j ν) (hz : FineZero i j ν)
    (hl : FineLayer i j ν) (hm : MirrorMoment i j ν) (hs : WideScreen i j ν) :
    Terminal.Subspace i j ν := by
  obtain ⟨A₀, hA₀, hh⟩ := prepared h hf hz hl hm
  refine ⟨A₀, fun A hA => ?_⟩
  have ha : 10 ≤ A := hA₀.trans hA
  obtain ⟨δ, hδ, e, he, _, hw⟩ := hs (A+10) (by linarith)
  obtain ⟨ε, hε, he', k, hk, b, hb, hres, η₀, hη₀, hp⟩ := hh A hA e he
  refine ⟨δ, hδ, fun γ hγ => ?_⟩
  obtain ⟨D, hD, η₁, hη₁, hd⟩ := hw γ hγ
  let d := max (A+10) (max (75*b) (6/Real.log 2))
  have hda : A+10 ≤ d := le_max_left _ _
  have hdb : 75*b ≤ d := le_max_of_le_right (le_max_left _ _)
  have hdn : 6/Real.log 2 ≤ d := le_max_of_le_right (le_max_right _ _)
  refine ⟨D, hD, min η₀ η₁, lt_min hη₀ hη₁, fun η hη hη' C₀ c C hc B => ?_⟩
  obtain ⟨C', hready⟩ := hp η hη (hη'.trans (min_le_left _ _)) C₀ B
  obtain ⟨r₀, R₀, h₀⟩ := (hready.both (Along.order
    ((scales ha).and (Mesh.refinement ha hε))))
  obtain ⟨r₁, R₁, h₁⟩ := hd d hda η hη (hη'.trans (min_le_right _ _)) C₀ c C hc
  refine ⟨C', max r₀ r₁, max 1 (max R₀ R₁), fun R hR hrec r hr hlast s w τ
    hs hs' hw hw' hτ hτ' K m T step hm hT p a t _ hshort => ?_⟩
  have hR' := le_of_max_le_right hR
  obtain ⟨hready, hg, hmsh⟩ := h₀ R (le_of_max_le_left hR') hrec r (le_of_max_le_left hr)
  obtain ⟨g, W, hscale⟩ := hg R (le_of_max_le_left hR) hlast
  obtain ⟨M⟩ := hscale.mesh p hε
  obtain ⟨P⟩ := hres.basis hk hb M
  refine hready P hshort ?_
  exact h₁ R (le_of_max_le_right hR') hrec r (le_of_max_le_right hr) s w τ
    hs hs' hw hw' hτ hτ' K m T step hm hT p a t hshort M.whole M.whole_range
    P.Index (Fintype.card M.Part) P.onSites P.layer M.width M.spacing
    (M.number_le hdn) (M.width_ge (by linarith)) (P.coarse (hmsh M) he' (by linarith) hdb)

/-- The mixed estimate in slow/subspace.md and the projection correction
in slow/fold.md, through the bound for the original coordinates. -/
theorem result (h : Setting β ν i j) (hf : FinePoint i j ν) (hl : FineLayer i j ν)
    (hm : MirrorMoment i j ν) : Terminal.Subspace i j ν :=
  subspace h hf.coarse (Fine.zero h) hl hm (wide_screen h)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
