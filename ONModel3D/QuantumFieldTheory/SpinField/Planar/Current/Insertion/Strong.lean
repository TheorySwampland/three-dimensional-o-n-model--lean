module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Unfold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Strong

/-! S21 (5) on arbitrary compact sets, with the position of the current among
the integrated variables. The norm includes all coincident positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open Lattice.PointSplitting (StrongLimit continuumPair density)
open Lattice.Contact (ratio_toReal ratio_ne_zero ratio_ne_top)
open scoped Topology ENNReal ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {G : Mixed}
  {v : Point 2} {n : ℕ}

private def part (n : ℕ) : Config 2 (n + 1) ≃ᵐ Point 2 × Config 2 n :=
  MeasurableEquiv.piFinSuccAbove (fun _ => Point 2) 0

private theorem part_apply (x : Config 2 (n + 1)) : part n x = (x 0, Fin.tail x) := rfl

private theorem part_preserving : MeasurePreserving (part n) :=
  volume_preserving_piFinSuccAbove (fun _ => Point 2) 0

/-- A compact set lies in one box after separating the current position. -/
private theorem compact_box {A : Set (Config 2 (n + 1))} (hA : IsCompact A) :
    ∃ L : Set (Point 2), volume L ≠ ⊤ ∧ ∀ f : Point 2 × Config 2 n → ℝ≥0∞,
      ∫⁻ x in A, f (x 0, Fin.tail x) ≤ ∫⁻ w, f w ∂boxLaw L n := by
  obtain ⟨R, hR⟩ := hA.exists_bound_of_continuousOn continuous_id.continuousOn
  let L := Metric.closedBall (0 : Point 2) R
  refine ⟨L, measure_closedBall_lt_top.ne, fun f => ?_⟩
  let Y := L ×ˢ (Set.univ.pi fun _ : Fin n => L)
  have hsub : A ⊆ part n ⁻¹' Y := by
    intro x hx
    have hb (i : Fin (n + 1)) : x i ∈ L := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_pi_norm x i).trans (hR x hx)
    exact ⟨hb 0, fun i _ => hb i.succ⟩
  refine (lintegral_mono_set hsub).trans (le_of_eq ?_)
  rw [boxLaw_eq]
  exact part_preserving.setLIntegral_comp_preimage_emb (part n).measurableEmbedding f Y

theorem spacing_zero {h : ℕ → Spacing} (hh : Tendsto h atTop atBot) :
    Tendsto (fun k => (h k).val) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun k => ha.trans (h k).property,
    fun a ha => ?_⟩
  filter_upwards [hh.eventually_le_atBot (⟨a / 2, half_pos ha⟩ : Spacing)] with k hk
  exact lt_of_le_of_lt (show (h k).val ≤ a / 2 from hk) (half_lt_self ha)

/-- The continuum half of the strong point splitting, at every direction. -/
theorem continuum_strongLimit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : IsConformalScalingLimit ν S z μ M W K Δ) (hs : HasPairLimit K G Δ B)
    (hg : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x})
    (l : Fin n → Fin 2) (hv : radius v = 1) {h : ℕ → Spacing}
    (hh : Tendsto h atTop atBot) :
    StrongLimit (fun k => continuumPair K Δ B l v (h k)) (fun _ => density G l v) := by
  intro A hA ρ
  obtain ⟨L, hL, hbox⟩ := compact_box hA
  obtain ⟨hP, hH, hlim⟩ := box_limit (q := 12 / 11) hν hS hl hs hg hv (by norm_num)
    (by linarith [hl.upper]) (by norm_num) hL l (fun k => (h k).property) (spacing_zero hh)
  have hq := part_preserving (n := n).quasiMeasurePreserving
  have hPm (k : ℕ) : AEStronglyMeasurable (continuumPair K Δ B l v (h k)) := by
    have hm := (pair_measurable hl B (h k).property hv l).comp_quasiMeasurePreserving hq
    refine hm.congr (.of_forall fun x => ?_)
    exact (continuumPair_eq K Δ B l v (h k) x).symm
  have hHm : AEStronglyMeasurable (density G l v) := by
    have hm := (flow_measurable hg v l).comp_quasiMeasurePreserving hq
    exact hm.congr (.of_forall fun x => (density_eq G l v x).symm)
  constructor
  · filter_upwards [hP] with k hk
    constructor
    · change eLpNorm (continuumPair K Δ B l v (h k)) (12 / 11) ρ < ⊤
      rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top ratio_ne_zero ratio_ne_top
        (hPm k).restrict, ratio_toReal]
      simp only [continuumPair_eq]
      exact (hbox fun w => ‖pair K Δ B (h k).val v w.1 l w.2‖ₑ ^ (12 / 11 : ℝ)).trans_lt
        hk.lt_top
    · change eLpNorm (density G l v) (12 / 11) ρ < ⊤
      rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top ratio_ne_zero ratio_ne_top
        hHm.restrict, ratio_toReal]
      simp only [density_eq]
      exact (hbox fun w => ‖flow G v l w.1 w.2‖ₑ ^ (12 / 11 : ℝ)).trans_lt hH.lt_top
  · have hm (k : ℕ) : AEStronglyMeasurable
        (continuumPair K Δ B l v (h k) - density G l v) ρ := ((hPm k).sub hHm).restrict
    simp only [eLpNorm_eq_lintegral_rpow_eNorm_toReal ratio_ne_zero ratio_ne_top (hm _),
      ratio_toReal]
    have hz : Tendsto (fun k => ∫⁻ x, ‖(continuumPair K Δ B l v (h k) - density G l v) x‖ₑ ^
        (12 / 11 : ℝ) ∂ρ) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => zero_le) fun k => ?_
      simp only [Pi.sub_apply, continuumPair_eq, density_eq]
      exact hbox fun w => ‖pair K Δ B (h k).val v w.1 l w.2 - flow G v l w.1 w.2‖ₑ ^
        (12 / 11 : ℝ)
    simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / (12 / 11))]
      using hz.ennrpow_const (1 / (12 / 11))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion
end
