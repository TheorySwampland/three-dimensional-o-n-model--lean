module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Endpoint.Square
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Cut
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Major
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Tensor

/-! Use the observed cut for a single strict live projection, onset/last.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Last

open MeasureTheory Matrix Finset Report Ladder Endpoint


open Schatten (norm top)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R k d : ℕ}
    {B : Control.Board μ s w R K J} {j : Fin K} {ξ : Record K}
    {f : ℕ → Record K → Prop} {a δ : ℝ}

theorem cut (ha : 0 ≤ a) (h : B.inside f a δ j ξ) (I : Mark R) :
    norm 4 (Schatten.lift Report.final (B.coeff I) Report.table j (B.G j ξ)) ≤
      ((a+2)*I.size^(δ/2))^2 := by
  obtain ⟨M,-,hM,hcost⟩ := Control.Board.cut_before ha h j.isLt I
  rw [Schatten.live_frozen Report.final (B.coeff I) Report.table (fun t => B.G t ξ) j]
  change norm 4 (Schatten.cut Report.final (j.val+1) (B.current I ξ j)) ≤ _
  rw [Schatten.cut_eq]
  have hV : top (Schatten.stay (n := Cell J K ↥(slab s w R)) Report.final (j.val+1)) ≤ 1 :=
    Cap.diagonal_le fun i => by split_ifs <;> simp
  exact (Schatten.norm_sandwich_le (by norm_num) hV _).trans
    ((Schatten.norm_mono (by norm_num) (B.current_pos I ξ j) (hM j le_rfl)).trans
      (Real.sqrt_le_iff.mp hcost).2)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Last
end
