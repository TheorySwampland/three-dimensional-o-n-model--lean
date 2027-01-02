module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Recenter

/-! Use the common bound at the original center. Each chosen one-dimensional expansion retains its genuine radius and the normality of all its coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family

open Filter
open scoped Classical Topology NNReal ENNReal

variable {V B E F G : Type}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {δ : V → B} {f : V → ℝ → E} {g : V → ℝ → F}

open Network Network.Flow
open Acceleration.Start
open Acceleration.Start.Transfer

theorem series_at {x : ℝ → E} {p : FormalMultilinearSeries ℝ ℝ E} (hp : HasFPowerSeriesAt x p 0) :
    ∃ s > (0:ℝ≥0), ∀ t : ℝ, ‖t‖ < (s:ℝ) →
      HasSum (fun k => t^k • p.coeff k) (x (0+t)) := by
  obtain ⟨R,h⟩ := hp
  obtain ⟨s,hs,hs'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h.r_pos
  refine ⟨s,ENNReal.coe_pos.mp hs,fun t ht => ?_⟩
  have ht' : t ∈ Metric.eball 0 R :=
    mem_eball_zero_iff.mpr ((ENNReal.coe_lt_coe.mpr (show ‖t‖₊ < s from ht)).trans hs')
  exact (h.hasSum ht').congr_fun fun k => by
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff]

theorem Across.vector (h : Across δ f) (hd : ∀ i, ‖δ i‖ ≤ 1) :
    ∃ K ≥ (1:ℝ), ∀ i, ∃ s > (0:ℝ≥0), Nonempty (VectorSeries.Series (f i) K s 0) := by
  obtain ⟨K,hK,hb⟩ := h.bound hd
  refine ⟨K,hK,fun i => ?_⟩
  obtain ⟨p,hp⟩ := h.analytic i
  obtain ⟨s,hs,he⟩ := series_at hp
  exact ⟨s,hs,⟨p.coeff,hb _ _ hp,he⟩⟩

variable {P Q : Type} [MeasurableSpace P] [MeasurableSpace Q]

theorem Across.kernel {f : V → ℝ → Transfer.Map P Q} (h : Across δ f)
    (hd : ∀ i, ‖δ i‖ ≤ 1) (hn : ∀ i t, Transfer.Normal (f i t)) :
    ∃ K ≥ (1:ℝ), ∀ i, ∃ s > (0:ℝ≥0),
      Nonempty (Transfer.Series (fun _ _ => True) (f i) K s 0) := by
  obtain ⟨K,hK,hb⟩ := h.bound hd
  refine ⟨K,hK,fun i => ?_⟩
  obtain ⟨p,hp⟩ := h.analytic i
  obtain ⟨s,hs,he⟩ := series_at hp
  have hu (t) : Transfer.Supported (fun _ _ => True) (f i t) := by
    intro x g hg
    have h₀ : g = 0 := Table.ext fun y => hg y trivial
    rw [h₀,map_zero]
    rfl
  have hh := Transfer.coefficient hp (.of_forall (hn i)) (.of_forall hu)
  exact ⟨s,hs,⟨p.coeff,hb _ _ hp,fun k => (hh k).1,fun k => (hh k).2,he⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family
end
