module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Mesh

/-! A shifted series retains the same estimates even when the cutoff and the depth are functions of the starting time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1400000

open Filter Asymptotics Meet Meet.Weight Finset
open Selection.Path Selection.Path.Series
open scoped Topology

variable {X E R Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup R] [NormedSpace ℝ R]
    {l : Filter ℕ} {w v A : ℕ → ℝ} {N : ℕ → ℕ} {d : ℕ → X}
    {T : Space Ω E R} {Z Y : ℕ → E}
    {p q : Family ℕ X E} {P Q : ℕ → ℕ → Family ℕ X E}
    {C C' : ℕ → ℕ → E →L[ℝ] E}

theorem reindex_data {u : ℕ → ℕ → FormalMultilinearSeries ℝ X E}
    (h : Meet.Weight.Data l T A N p Z u) {τ : ℕ → ℕ} (ht : Tendsto τ l l) :
    Meet.Weight.Data l T (A ∘ τ) (N ∘ τ) (p ∘ τ) (Z ∘ τ) (u ∘ τ) where
  stationary := by
    obtain ⟨c,hc,K,hK,hv⟩ := h.stationary
    exact ⟨c,hc,K,hK,ht.eventually hv⟩
  level i := by
    obtain ⟨C,hC,c,hc,K,hK,δ,hδ,he,hb⟩ := h.level i
    refine ⟨C,hC,c,hc,K,hK,δ,hδ,ht.eventually he,?_⟩
    intro ε hε
    obtain ⟨L,hL,hu⟩ := hb ε hε
    exact ⟨L,hL,ht.eventually hu⟩
  rough := by
    obtain ⟨C,hC,H,hH,hb⟩ := h.rough
    refine ⟨C,hC,H,hH,?_⟩
    intro i ε hε
    obtain ⟨K,hK,hu⟩ := hb i ε hε
    exact ⟨K,hK,ht.eventually hu⟩

theorem reindex_room {J : ℕ → ℝ} {τ : ℕ → ℕ} (hw : PositiveScale l w)
    (ht : Tendsto τ l l) (h : (w ∘ τ) =O[l] w) (hJ : Depth.Common l w J) :
    Room l w ((Meet.Weight.threshold w J) ∘ τ) ((actual w J) ∘ τ) := by
  obtain ⟨h₁,h₂,_⟩ := Meet.Weight.separation hw hJ.nonneg hJ.room
  have hv : PositiveScale l (w ∘ τ) := ⟨ht.eventually hw.pos,hw.zero.comp ht⟩
  have hu : Meet.window w =O[l] (Meet.window w ∘ τ) := Move.window_bound hw hv h
  exact Room.of_little hw (hu.trans_isLittleO (h₁.comp_tendsto ht))
    (h₂.comp_tendsto ht) (Eventually.of_forall fun _ => Real.sqrt_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
