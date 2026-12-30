module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One error allowance is enough for both reconstructions,
independently of the widths, the masks and the row counts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet

open MeasureTheory Filter StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor)
open Recovery.Letter.Window (Near)
open Recovery.Letter.Change (free factor factor_pos)
open Equator.Window
open Block (width)
open Draw (Rebuild)

def Valid (ν : Mesh.Grid.Law) (ε δ : ℝ) (H : Type) [Fintype H] (q : ℕ) (d K m : ℝ) (L : ℕ) :
    Prop :=
  ∀ {E I J U : Type} [MeasurableSpace E] [MeasurableSpace U] [Fintype I] [Fintype J]
    {π : Measure E} [IsProbabilityMeasure π] {ρ : Measure U} [IsProbabilityMeasure ρ]
    {c : Site} (A : First E I q d K m c L) (B : Second H J q d K c L)
    {g : U → H → unitInterval}, MeasurePreserving g ρ volume →
    ∀ {Z W : Type} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
      [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
      {P : Sensor Z c L} {Q : Sensor W c L},
      Rebuild P π (A.rows (boxSum ν (width L))) δ →
      Rebuild Q ρ (fun i σ e => B.rows (boxSum ν (width L)) m i σ (g e)) δ →
      Everywhere (P.pair Q) ε

private theorem reserve {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ε/2 + Recovery.Letter.Change.factor * (∑ _ : Near, (δ+δ)) ≤ ε := by
  let C := 1 + Recovery.Letter.Change.factor * (Fintype.card Near : ℝ) * 2
  have hf := factor_pos
  have hC : 0 < C := by unfold C; positivity
  let δ := ε/2/C
  have hd : 0 < δ := div_pos (half_pos hε) hC
  have he : C * δ = ε/2 := mul_div_cancel₀ _ hC.ne'
  refine ⟨δ,hd,?_⟩
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold C at he
  linarith only [he,hd]

set_option maxHeartbeats 500000 in
theorem valid {ν : Mesh.Grid.Law} {η B : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hη : 0 < η) (hB : 0 < B)
    (hg : ∀ r, Charge.Regular (boxSum ν) (3/2 + η) B r) (hA : Ramp.Shell.Average ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ K : ℝ, 1 ≤ K →
      ∀ (H : Type) [Fintype H], ∀ᶠ m : ℝ in atTop, ∃ d > (0:ℝ), ∀ᶠ L : ℕ in atTop,
      ∀ q ≥ q₀, Valid ν ε δ H q d K m L := by
  obtain ⟨δ,hδ,hpay⟩ := reserve hε
  obtain ⟨q₀,hq₀,h⟩ := sheet_average hν ht hη hB hg hA (half_pos hε)
  refine ⟨δ,hδ,q₀,hq₀,fun K hK H _ => ?_⟩
  filter_upwards [h K hK H] with m hm
  obtain ⟨d,hd,hm⟩ := hm
  refine ⟨d,hd,?_⟩
  filter_upwards [hm] with L hL
  intro q hq E I J U _ _ _ _ π _ ρ _ c A B g hu Z W _ _ _ _ _ _ P Q D T n hn v hv
  let R := D.pair T
  refine le_trans (hL (a := fun b => A.weight (v+b.val)) hq (first_second A B v)
    (fun b => A.measurable _) hu (P.pair Q) (fun b => R.decoder (v+b.val))
      (δ := fun _ => δ+δ) hn hv ?_ ?_) hpay
  · intro b
    simp_rw [← rows_together A B g]
    exact R.integrable _ _
  · intro b
    simp_rw [← rows_together A B g]
    exact R.bound (Recovery.Layer.Match.Draw.reference c L ((mem_move v b.val).mpr b.property))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet
end
