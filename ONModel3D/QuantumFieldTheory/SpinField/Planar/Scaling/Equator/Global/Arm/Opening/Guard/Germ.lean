module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ.Zero
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ.Frame
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Reverse
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Extension.Contraction
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The magnetic germ of a line segment

In every nonzero magnetic limit the information in small neighbourhoods of a
line segment about any bounded reading tends to zero. A reading in the germ is
moved to the last axis by a rigid motion. There it is thin, hence constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard

open MeasureTheory Filter QFTInfra.Foundation Metric
open Critical NonGaussian Scaling
open Guard.Germ (Setting Thin Move exists_setting exists_frame frame_tube)
open Recovery.Strong.Magnetic (info info_le info_mono Window record evaluate)
open QFTInfra.WightmanAxiom (JointDistribution)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ P : FieldLaw 2}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {p q : Point 2} {Y : Field 2 → ℝ}

private theorem scaled {U : Set (Point 2)} (c : ℝ) (hY : Measurable[info U] Y) :
    Measurable[info U] fun ω => Y (c • ω) := by
  obtain ⟨F, hF, rfl⟩ := hY.exists_eq_measurable_comp
  let _ : MeasurableSpace (Field 2) := info U
  refine hF.comp (f := fun ω => record U (c • ω)) (Measurable.of_eval fun f => ?_)
  exact (evaluate f.property.1 f.property.2).const_mul c

/-- A bounded centered reading of the germ of a segment is zero. -/
private theorem segment_zero (hs : Setting P M W) (hm : IsPositiveMultiple μ P)
    (hY : ∀ h : ℝ, 0 < h → Measurable[info (thickening h (segment ℝ p q))] Y)
    (hb : ∀ ω, |Y ω| ≤ 1) (hz : ∫ ω, Y ω ∂μ.toMeasure = 0) : Y =ᵐ[μ.toMeasure] 0 := by
  obtain ⟨c, rfl⟩ := hm
  obtain ⟨g, l, hl, hg⟩ := exists_frame p q
  have hc : Measurable fun ω : Field 2 => c.val • ω := (continuous_const_smul c.val).measurable
  have hy : Measurable Y := (hY 1 one_pos).mono (info_le _) le_rfl
  have hv : Measurable fun ω => Y (c.val • ω) := hy.comp hc
  have he : ∫ ω, Y ω ∂(P.map fun ω => c.val • ω).toMeasure =
      ∫ ω, Y (c.val • ω) ∂P.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map hc.aemeasurable hy.aestronglyMeasurable
  have ht : Thin P (l + 1) fun ω => Y (c.val • g.act ω) := by
    refine ⟨fun h hh => ?_, fun _ => hb _, ?_⟩
    · obtain ⟨r, hr, hi⟩ := frame_tube hl hg hh
      exact Move.act_local (scaled c.val (hY r hr)) hi
    · exact (hs.invariant g hv).trans (he.symm.trans hz)
  have hp := hs.preserving g
  have hs' : MeasurableSet {ω : Field 2 | Y (c.val • ω) = 0} := hv (measurableSet_singleton 0)
  have h₀ : ∀ᵐ ω ∂P.toMeasure, Y (c.val • ω) = 0 := by
    have h := (ae_map_iff hp.measurable.aemeasurable (μ := P.toMeasure) hs').mpr
      (hs.thin_ae_zero ht)
    rwa [hp.map_eq] at h
  rw [ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff hc.aemeasurable (hy (measurableSet_singleton 0))).mpr h₀

private theorem radii_antitone : Antitone fun n : ℕ => 1 / (n + 1 : ℝ) := fun _ _ h =>
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)

/-- The conditional mean on the common information is the mean. -/
private theorem germ_mean (hs : Setting P M W) (hm : IsPositiveMultiple μ P)
    {X : Field 2 → ℝ} (hX : Measurable X) (hx : ∀ ω, X ω ∈ Set.Icc (0:ℝ) 1) :
    μ.toMeasure[X | ⨅ n : ℕ, info (thickening (1 / (n + 1 : ℝ)) (segment ℝ p q))] =ᵐ[μ.toMeasure]
      fun _ => ∫ η, X η ∂μ.toMeasure := by
  let T : ℕ → MeasurableSpace (Field 2) := fun n =>
    info (thickening (1 / (n + 1 : ℝ)) (segment ℝ p q))
  let Z := μ.toMeasure[X | ⨅ n, T n]
  let m := ∫ η, X η ∂μ.toMeasure
  let Y (ω : Field 2) := max 0 (min 1 (Z ω)) - m
  have hle : (⨅ n, T n) ≤ borel (Field 2) := iInf_le_of_le 0 (info_le _)
  have hi : Integrable X μ.toMeasure := .of_bound hX.aestronglyMeasurable 1
    (.of_forall fun ω => abs_le.mpr ⟨by linarith only [(hx ω).1], (hx ω).2⟩)
  have hm₀ : 0 ≤ m := integral_nonneg fun ω => (hx ω).1
  have hm₁ : m ≤ 1 := by
    refine (integral_mono hi (integrable_const (1 : ℝ)) fun ω => (hx ω).2).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  have hZ₀ : 0 ≤ᵐ[μ.toMeasure] Z := condExp_nonneg (.of_forall fun ω => (hx ω).1)
  have hZ₁ : Z ≤ᵐ[μ.toMeasure] fun _ => 1 := by
    have h := condExp_mono (m := ⨅ n, T n) hi (integrable_const (1 : ℝ))
      (.of_forall fun ω => (hx ω).2)
    rwa [condExp_const hle] at h
  have he : Y =ᵐ[μ.toMeasure] fun ω => Z ω - m := by
    filter_upwards [hZ₀, hZ₁] with ω h₀ h₁
    change max 0 (min 1 (Z ω)) - m = Z ω - m
    rw [min_eq_right h₁, max_eq_right (show 0 ≤ Z ω from h₀)]
  have hy : Measurable[⨅ n, T n] Y := by
    have hz : Measurable[⨅ n, T n] Z := stronglyMeasurable_condExp.measurable
    exact (measurable_const.max (measurable_const.min hz)).sub_const m
  have hzero := segment_zero (p := p) (q := q) (Y := Y) hs hm (fun h hh => ?_) (fun ω => ?_) ?_
  · filter_upwards [he, hzero] with ω h₁ h₂
    rw [h₁] at h₂
    exact sub_eq_zero.mp h₂
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hh
    exact hy.mono ((iInf_le T n).trans (info_mono (thickening_mono hn.le _))) le_rfl
  · have h₀ : 0 ≤ max 0 (min 1 (Z ω)) := le_max_left _ _
    have h₁ : max 0 (min 1 (Z ω)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    exact abs_le.mpr ⟨by linarith only [h₀, hm₁], by linarith only [h₁, hm₀]⟩
  · rw [integral_congr_ae he, integral_sub integrable_condExp (integrable_const m),
      integral_condExp hle, integral_const, probReal_univ, one_smul, sub_self]

/-- The magnetic field near a line segment has no information in the limit. -/
theorem germ (hν : IsFreeBoundaryState betaChi ν) : Germ ν := by
  intro S z a μ hS ha ht hμ p q X hX hx
  obtain ⟨P, M, W, hs, hm⟩ := exists_setting hν hS ha ht hμ
  let K := segment ℝ p q
  let m := ∫ η, X η ∂μ.toMeasure
  let φ (h : ℝ) := ∫ ω, ((μ.toMeasure[X | info (thickening h K)]) ω - m) ^ 2 ∂μ.toMeasure
  have hl : MemLp X 2 μ.toMeasure := .of_bound hX.aestronglyMeasurable 1
    (.of_forall fun ω => abs_le.mpr ⟨by linarith only [(hx ω).1], (hx ω).2⟩)
  have hu : Antitone fun n : ℕ => info (thickening (1 / (n + 1 : ℝ)) K) := fun _ _ h =>
    info_mono (thickening_mono (radii_antitone h) K)
  have hsq := Recovery.Separation.Boundary.Reverse.square (ρ := μ.toMeasure) hu
    (fun _ => info_le _) hl
  have hφ : Tendsto (fun n : ℕ => φ (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    refine hsq.congr fun n => integral_congr_ae ?_
    filter_upwards [germ_mean (p := p) (q := q) hs hm hX hx] with ω h
    rw [h]
  have hmono {r t : ℝ} (hrt : r ≤ t) : φ r ≤ φ t := by
    have hsub : info (thickening r K) ≤ info (thickening t K) :=
      info_mono (thickening_mono hrt K)
    have h := Recovery.Strong.Extension.contraction (μ := μ.toMeasure)
      (info (thickening r K)) (hl.condExp (m := info (thickening t K)) one_le_two)
      (memLp_const m)
    refine (integral_congr_ae ?_).trans_le h
    filter_upwards [condExp_condExp_of_le (μ := μ.toMeasure) (f := X) hsub (info_le _)] with ω he
    rw [he, condExp_const (info_le _)]
  change Tendsto φ (𝓝[>] 0) (𝓝 0)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n, hn⟩ := (hφ.eventually (gt_mem_nhds hε)).exists
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity)] with r hr
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact (hmono hr.2.le).trans_lt hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard
