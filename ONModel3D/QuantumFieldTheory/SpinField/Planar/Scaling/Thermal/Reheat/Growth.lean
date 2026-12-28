module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Relative
import Mathlib.Analysis.SpecificLimits.Basic

/-! Transfer of the two strict powers to arbitrary fixed physical
separations, as in `xy-cft/uniqueness.md` (3). No division by a limiting
two-point function is used until its positivity is known. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
variable {G : ℝ → ℝ} {η c C x y : ℝ} {hu : ∀ i, 0 < u i}

theorem floor_ratio (ht : Tendsto u atTop atTop) (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun i => (⌊y * (u i : ℝ)⌋₊ : ℝ) / ⌊x * (u i : ℝ)⌋₊) atTop (𝓝 (y / x)) := by
  have hn : Tendsto (fun i => (u i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  have hr := ((tendsto_nat_floor_mul_div_atTop hy.le).comp hn).div
    ((tendsto_nat_floor_mul_div_atTop hx.le).comp hn) hx.ne'
  refine hr.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with i hi
  exact div_div_div_cancel_right₀ hi.ne' _ _

theorem AxisLimit.growth (h : AxisLimit ν S p T q u hu G)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q) (ht : Tendsto u atTop atTop)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) :
    ∃ d D : ℝ, 0 < d ∧ 0 < D ∧ ∀ x y : ℝ, 0 < x → x ≤ y →
      d * (y / x) ^ (1 + η) * G y ≤ G x ∧ G x ≤ D * (y / x) ^ (3 / 2 - η) * G y := by
  obtain ⟨n, d, D, _, hd, hD, hax⟩ := hg.axial_bounds hη hc hC
  refine ⟨d, D, hd, hD, ?_⟩
  intro x y hx hxy
  have hy := hx.trans_le hxy
  let t (i : ℕ) := (⌊y * (u i : ℝ)⌋₊ : ℝ) / ⌊x * (u i : ℝ)⌋₊
  let f (i : ℕ) := value ν S p T q (u i) (hu i)
  have hb : ∀ᶠ i in atTop, d * t i ^ (1 + η) * f i y ≤ f i x ∧
      f i x ≤ D * t i ^ (3 / 2 - η) * f i y := by
    filter_upwards [eventually_band hT hq ht, eventually_short hT hq ht hz y,
      ((tendsto_nat_floor_mul_atTop _ hx).comp ht).eventually_ge_atTop n] with i hi hm hn
    have hle := Nat.floor_mono (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg (u i)))
    obtain ⟨hl, hr⟩ := hax _ hi _ _ hn hle (hm _ (Nat.floor_le (by positivity)))
    have hn₀ := sq_nonneg (probeUnit ν S p (reciprocal (u i) (hu i))).val
    dsimp only [f, value, row, t]
    rw [mul_left_comm (d * _), mul_left_comm (D * _)]
    exact ⟨mul_le_mul_of_nonneg_left hl hn₀, mul_le_mul_of_nonneg_left hr hn₀⟩
  have hr := floor_ratio ht hx hy
  have hpow (a b : ℝ) := ((hr.rpow_const (p := b)
    (.inl (div_pos hy hx).ne')).const_mul a).mul (h y hy)
  exact ⟨le_of_tendsto_of_tendsto (hpow d _) (h x hx) (hb.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto (h x hx) (hpow D _) (hb.mono fun _ h => h.2)⟩

/-- A single short-distance lower bound gives strict positivity on the
whole axis, including separations smaller than the initial one. -/
theorem AxisLimit.strict (h : AxisLimit ν S p T q u hu G)
    (ha : Anchor ν S p T q u hu)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q) (ht : Tendsto u atTop atTop)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) :
    Strict G η := by
  obtain ⟨d, D, hd, hD, hb⟩ := h.growth hT hq ht hz hg hη hc hC
  obtain ⟨r, hr, a, ha, hl⟩ := ha
  have hp := ha.trans_le (ge_of_tendsto (h r hr) hl)
  refine ⟨hη, fun x hx => ?_, d, D, hd, hD, hb⟩
  rcases le_total x r with hxr | hrx
  · exact lt_of_lt_of_le (by positivity) (hb x r hx hxr).1
  · exact pos_of_mul_pos_right (hp.trans_le (hb r x hr hrx).2) (by positivity)

theorem Strict.relative (h : Strict G η) : Heat.Relative G := by
  obtain ⟨d, D, hd, hD, hg⟩ := h.growth
  exact Heat.Relative.of_growth h.gap.le hd hD (fun y hy => ⟨y, hy, le_rfl, h.positive _ hy⟩) hg

theorem Strict.ratio (h : Strict G η) :
    ∃ d D : ℝ, 0 < d ∧ 0 < D ∧ ∀ x y : ℝ, 0 < x → x ≤ y →
      d * (y / x) ^ (1 + η) ≤ G x / G y ∧ G x / G y ≤ D * (y / x) ^ (3 / 2 - η) := by
  obtain ⟨d, D, hd, hD, hg⟩ := h.growth
  refine ⟨d, D, hd, hD, fun x y hx hxy => ?_⟩
  have hy := h.positive y (hx.trans_le hxy)
  exact ⟨(le_div_iff₀ hy).mpr (hg x y hx hxy).1, (div_le_iff₀ hy).mpr (hg x y hx hxy).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
