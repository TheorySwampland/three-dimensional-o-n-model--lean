module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Germ

/-! Bound the series obtained by appending a varying letter to a varying response, including the derivative term at the same base point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Filter Finset
open Acceleration.Start.Transfer
open scoped Classical Topology NNReal

variable {V W Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → V} {g : ℝ → W} {h : ℝ → Y} {C : V →L[ℝ] W →L[ℝ] Y}
    {K L s : ℝ} {ρ : ℝ≥0}

namespace Germ

def bilinear [CompleteSpace Y] (e : Germ K f) (d : Germ L g)
    (C : V →L[ℝ] W →L[ℝ] Y) (hC : ‖C‖ ≤ 1) :
    Germ (2*(K*L)) (fun t => C (f t) (g t)) := by
  refine ⟨one_le_mul_of_one_le_of_one_le one_le_two
    (one_le_mul_of_one_le_of_one_le e.one d.one),paired C e.z d.z,
      paired_bound hC e.one d.one e.bound d.bound,?_⟩
  filter_upwards [e.sum,d.sum,absolute e.one e.bound,absolute d.one d.bound] with t ha hb hc hd
  refine (paired_sum hC ha hb hc hd).congr_fun fun n => ?_
  rw [paired,paired,Finset.smul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [map_smul C,_root_.smul_apply,map_smul,smul_smul,← pow_add,mem_antidiagonal.mp hj]

def apply [CompleteSpace W] {D : ℝ → V →L[ℝ] W} (d : Germ L D) (e : Germ K f) :
    Germ (2*(L*K)) (fun t => D t (f t)) :=
  d.bilinear e (ContinuousLinearMap.id ℝ _) ContinuousLinearMap.norm_id_le

def formal (e : Germ K f) : FormalMultilinearSeries ℝ ℝ V :=
  fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (e.z n)

theorem coeff (e : Germ K f) (n : ℕ) : e.formal.coeff n = e.z n := by
  simp [formal,FormalMultilinearSeries.coeff,ContinuousMultilinearMap.mkPiRing_apply]

theorem represented (e : Germ K f) : HasFPowerSeriesAt f e.formal 0 := by
  rw [hasFPowerSeriesAt_iff]
  simpa only [zero_add,coeff] using e.sum

theorem radius (e : Germ K f) :
    ∃ ρ > (0:ℝ≥0), ∀ t : ℝ, ‖t‖ < (ρ:ℝ) → HasSum (fun n => t^n • e.z n) (f t) := by
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp e.sum
  refine ⟨⟨r,hr.le⟩,hr,fun t ht => hh ?_⟩
  rwa [dist_zero_right]

end Germ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
