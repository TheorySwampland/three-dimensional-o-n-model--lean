module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Profile
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Geometry

/-! A common lower bound at sufficiently short, strictly positive
separation for every bounded interval of doses. All radii and the
critical probe multiplier refer to one realizing sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (betaChi_pos)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q y Δ : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}

/-- A critical realization suffices. A heated subsequence has not yet
been selected, and the dose and positive separation can move. -/
theorem short_positive (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hT : Tendsto T atTop atTop) (hy : 0 < y) (hr : Ratio T u y)
    (ha : OneArm ν) (hf : ∀ᶠ M in atTop, Forest ν T M) (hq : 0 ≤ q)
    (hu : Tendsto u atTop atTop) {hu' : ∀ i, 0 < u i}
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (reciprocal (u i) (hu' i)))
      atTop (𝓝 Q)) (hd : Scales Q Δ) (hΔ : Δ < 3/2) :
    ∃ r > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ i in atTop, ∀ t ∈ Set.Icc 0 q, ∀ s ∈ Set.Ioc 0 r,
      c ≤ Reheat.value ν S p T t (u i) (hu' i) s := by
  obtain ⟨a,ha',hw⟩ := short_window hν hT hu hy hr ha hf hq
  have hb := Ring.eventually_band (u := u) betaChi_pos (hT.comp hu) q
  have hβ : ∀ᶠ i in atTop, temperature betaChi T (u i) q ∈ Set.Ioc 0 betaChi := by
    filter_upwards [hb] with i hi
    have h := hi q ⟨hq,le_rfl⟩
    exact ⟨(half_pos betaChi_pos).trans_le h.1,h.2.2⟩
  obtain ⟨r,hr',c,hc,h⟩ := anchor_of_window hν hS hp hu hl hd hΔ hβ
    (zero_lt_one.trans ha') (by norm_num : (0:ℝ) < 1/2)
      (hw.mono fun _ h => h q ⟨hq,le_rfl⟩)
  refine ⟨r,hr',c,hc,?_⟩
  filter_upwards [h,hβ,hb] with i hi hiβ hib t ht s hs
  apply hi.trans
  rw [Reheat.value, Reheat.value, Reheat.row, Reheat.row]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have huq := (hib t ht).2.1
  exact ((free_regular hiβ).axial_antitone
    (Nat.floor_mono (mul_le_mul_of_nonneg_right hs.2 (Nat.cast_nonneg (u i))))).trans
      (PhaseDiagram.Threshold.free_twoPoint_mono hiβ.1.le huq _)

theorem anchor (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hT : Tendsto T atTop atTop) (hy : 0 < y) (hr : Ratio T u y)
    (ha : OneArm ν) (hf : ∀ᶠ M in atTop, Forest ν T M) (hq : 0 ≤ q)
    (h : HeatedLimit ν S p T q u Q P) (hd : Scales Q Δ) (hΔ : Δ < 3/2) :
    Reheat.Anchor ν S p T q u h.pos := by
  obtain ⟨r,hr',c,hc,hc'⟩ := short_positive hν hS hp hT hy hr ha hf hq
    h.strict.tendsto_atTop h.critical.1 hd hΔ
  exact ⟨r,hr',c,hc,hc'.mono fun _ hi => hi q ⟨hq,le_rfl⟩ r ⟨hr',le_rfl⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose
