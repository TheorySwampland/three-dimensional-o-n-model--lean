module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Primitive
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! For arbitrarily small loss, the entire jet of the shifted reading has the original diagram price. The location and height constants may be fixed first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured

open Filter Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant PowerSeries WordJet
open Network.Flow (Frame Wide)
open Meet.Resolvent (Sequence)
open Real (log exp)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} (o : F.Tables) (u : Wide)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w J : ℕ → ℝ}
    {p : Family ℕ X (Table.Map F.Tone)}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {ε δ : ℝ}


theorem slack (hε : 0 < ε) (F : Frame κ) (B : ℝ) :
    ∃ δ : ℝ, Time.Margin F δ ∧ δ*(B+(1+B)*log F.period) ≤ ε/2 := by
  have hd : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht := hd.mul_const (B+(1+B)*log F.period)
  rw [zero_mul] at ht
  exact ((Time.margin F).and (ht.eventually (ge_mem_nhds (half_pos hε)))).exists

theorem budget (F : Frame κ) {B W : ℝ} {a : ℤ} {z : Flow.Family}
    (hδ : 0 < δ) (hh : δ*(B+(1+B)*log F.period) ≤ ε/2) (hw : 1 ≤ W)
    (ha : |(a:ℝ)| ≤ B*W) (hz : Time.height F z ≤ B*W) :
    δ*(Time.height F z + (1+|(a:ℝ)|)*log F.period) ≤ ε/2*W := by
  calc
    _ ≤ δ*(B*W + (W+B*W)*log F.period) := mul_le_mul_of_nonneg_left (add_le_add hz
      (mul_le_mul_of_nonneg_right (add_le_add hw ha) (Real.log_pos F.period_gt).le)) hδ.le
    _ = δ*(B+(1+B)*log F.period)*W := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (zero_le_one.trans hw)

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4400 in
theorem uniform (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hR : Meet.Trajectory.Growth l (fun s => Meet.Trajectory.layer (R s)))
    (hp : BoundedCoeff l p)
    (k : ℕ) (B : ℝ) (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ n ≥ k, ∀ x : X, ‖x‖ ≤ 1 →
      ∀ a : ℤ, |(a:ℝ)| ≤ B*window w s →
      ∀ z : Flow.Family, Time.height F z ≤ B*window w s →
        testNorm k 1 (Read.word o u R p s n x a z) ≤
          Flow.load F.ratio.val F.cost u.val z * exp (ε*window w s) := by
  obtain ⟨δ,hδ,hh⟩ := slack hε F B
  choose D hD hv using Shift.direct o u hδ hw hJ hR hp
  let C₀ := ∑ i ∈ Finset.range (k+1), D i
  have hg := eventually_all.mpr (fun i : Fin (k+1) => hv i.val)
  filter_upwards [hw.large,hw.window_top.eventually_ge_atTop (C₀/(ε/2)),hg,
    Shift.window_stamp hw hJ F B B] with s hw' hC hd hs n hn x hx a ha z hz
  have hA : C₀ ≤ exp (ε/2*window w s) := by
    have he := (div_le_iff₀ (half_pos hε)).mp hC
    exact le_trans (by linarith only [he]) (Real.add_one_le_exp _)
  have hL := Flow.load_pos F.ratio.property F.cost_pos u.val z
  have ht := budget F hδ.pos hh hw' ha hz
  rw [Screen.norm_sum]
  refine le_trans (b := ∑ i ∈ Finset.range (k+1),
    Flow.load F.ratio.val F.cost u.val z * exp (ε/2*window w s) * D i) ?_ ?_
  · refine Finset.sum_le_sum fun i hi => ?_
    have hl := Finset.mem_range_succ_iff.mp hi
    refine (hd ⟨i,Finset.mem_range.mp hi⟩ n (hl.trans hn) x a z (hs a z ha hz)).trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) hL.le)
      (mul_le_of_le_one_right (hD i) (pow_le_one₀ (norm_nonneg _) hx))
      (mul_nonneg (hD i) (pow_nonneg (norm_nonneg _) _)) (by positivity)
  rw [← Finset.mul_sum,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le).trans_eq ?_) hL.le
  rw [← Real.exp_add]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured
end
