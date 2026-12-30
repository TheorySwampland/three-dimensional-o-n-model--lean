module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cross.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Split.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Split.Estimate

/-! At intermediate width ratios each coarse row fits into a
smaller testing tile. Only the heights of the two candidate reports
need to move there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cross

open MeasureTheory StatisticalMechanics NonGaussian
open Stress.Fixed.Construction
open Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (grouped combine)
open Recovery.Letter (Sensor)
open Recovery.Letter.Piece (Heights Row)
open Recovery.Letter.Quantize (Plan)
open Carrier.Tier (mix)
open UniqueCFT.Report (Law)
open Sheet (Projects)
open Split (Sufficient envelope Frozen chunk)

variable {A B H : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B]
    [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    {ν : Mesh.Grid.Law} {δ ε m : ℝ} {q r G g n L : ℕ} {c : Site}
    {P : Sensor A c L} {Q : Sensor B c (combine 1 L)}
    {Y : Plan H (volume : Measure (Heights q))}

set_option synthInstance.maxSize 512 in
theorem middle (hν : IsFreeBoundaryState betaChi ν) (R : Sheet.Range ν δ G q m)
    (t : Tolerance ε) (V : Regroup (ε/2)) (hδ : δ ≤ V.δ) (hG : 1 ≤ G)
    (hf : R.Fine r) (hL : R.N ≤ combine 1 L) (hg : V.start ≤ g)
    (hr : r = width g * n) (hn : 0 < n) (hd : ((q*n:ℕ):ℝ)⁻¹ ≤ R.narrow)
    (hs : Sufficient (Row q n) (envelope q n m 1) R.δ Y.m)
    (hy : Frozen Y ν r m t.δ) (hp : Projects ν q r m R.τ P) (hq : Projects ν q r m R.τ Q)
    (U S : Set Site) (a : Law (Y.Alphabet (Row q r × Fin 2))) :
    Everywhere ((masked (Draw.grid Y ν c (combine g (combine 1 L)) r m) a U).pair
      (mix (grouped (grouped P 1) g) (grouped Q g) S)) ε := by
  let T := mix (grouped P 1) Q (children g S)
  refine ((Same.refl _).pair (same_mix_group (grouped P 1) Q g S)).everywhere
    (Split.lift_grid hν t V hg hr hy U a T fun w => ?_)
  have h := Split.fixed Y hν c (combine 1 L) hr R.positive w R.height hn hd R.large hs
  obtain ⟨b,hb⟩ := h.mask (children g U) R.δ_pos.le
  exact ⟨b,(R.second hν hG hf hL hb hp hq (children g S)).mono hδ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cross
end
