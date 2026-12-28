module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring

/-! The upper bound in xy-cft/dose/whole.md (2). Two positive axial limits
at the largest dose suffice for the whole dose interval. The common magnetic
normalization cancels before the exponential estimate is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian (betaChi twoPoint)
open scoped Topology

section Free

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- The same rate is read on any coordinate axis of any realization of
the original free thermodynamic limit. -/
theorem tendsto_m_free (hβ : β ∈ Set.Ioc 0 betaChi) (hν : IsFreeBoundaryState β ν)
    (i : Fin 3) :
    Tendsto (fun n : ℕ => -Real.log (twoPoint ν (Pi.single i (n : ℤ))) / (n : ℝ))
      atTop (𝓝 (m β)) := by
  rw [free_unique hν (XY.freeState_free hβ.1.le), NonGaussian.Threshold.twoPoint_eq]
  simpa only [(free_regular hβ).axial_eq] using tendsto_m hβ

theorem twoPoint_axial_add_le_exp (hβ : β ∈ Set.Ioc 0 betaChi)
    (hν : IsFreeBoundaryState β ν) (i : Fin 3) (r n : ℕ) :
    twoPoint ν (Pi.single i (↑(r + n : ℕ) : ℤ)) ≤
      Real.exp (-(n : ℝ) * m β) * twoPoint ν (Pi.single i (r : ℤ)) := by
  rw [free_unique hν (XY.freeState_free hβ.1.le), NonGaussian.Threshold.twoPoint_eq,
    (free_regular hβ).axial_eq, (free_regular hβ).axial_eq]
  exact axial_add_le_exp hβ r n

theorem twoPoint_le_exp (hβ : β ∈ Set.Ioc 0 betaChi)
    (hν : IsFreeBoundaryState β ν) (x : Site) :
    twoPoint ν x ≤ Real.exp (-‖x‖ * m β) := by
  rw [free_unique hν (XY.freeState_free hβ.1.le)]
  exact spinTwoPoint_le_exp hβ x

end Free

variable {T q : ℕ → ℝ} {u : ℕ → ℕ} {L ρ A B : ℝ}

/-- Bounded doses may move with the lattice scale and may reach zero. -/
theorem tendsto_temperature_left (hT : Tendsto T atTop atTop) (hu : Tendsto u atTop atTop)
    (hq : ∀ᶠ i in atTop, q i ∈ Set.Icc 0 L) :
    Tendsto (fun i => temperature betaChi T (u i) (q i)) atTop (𝓝[≤] betaChi) := by
  have ht : Tendsto (fun i => T (u i)) atTop atTop := hT.comp hu
  have hpos := ht.eventually_gt_atTop 0
  have hzero : ∀ᶠ i in atTop, 0 ≤ q i / T (u i) :=
    (hq.and hpos).mono fun _ h => div_nonneg h.1.1 h.2.le
  have hd : Tendsto (fun i => q i / T (u i)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht.const_div_atTop L)
      hzero ((hq.and hpos).mono fun _ h => div_le_div_of_nonneg_right h.1.2 h.2.le)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, hzero.mono fun _ h => sub_le_self _ h⟩
  simpa only [temperature, sub_zero] using hd.const_sub betaChi

theorem tendsto_m_temperature (hT : Tendsto T atTop atTop) (hu : Tendsto u atTop atTop)
    (hq : ∀ᶠ i in atTop, q i ∈ Set.Icc 0 L) :
    Tendsto (fun i => m (temperature betaChi T (u i) (q i))) atTop (𝓝 0) :=
  tendsto_m_betaChi.comp (tendsto_temperature_left hT hu hq)

/-- At a fixed positive scale fraction, the near and far measurements
use the same lattice state, rounded radius and multiplicative unit. -/
theorem eventually_rate_lt_of_axial (hT : Tendsto T atTop atTop) (hu : Tendsto u atTop atTop)
    (hq : ∀ᶠ i in atTop, q i ∈ Set.Icc 0 L) (hρ : 0 < ρ) {z : ℕ → ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (hnear : Tendsto (fun i => z i *
      axial (XY.freeState (temperature betaChi T (u i) (q i))) ⌊ρ * (u i : ℝ)⌋₊)
      atTop (𝓝 A))
    (hfar : Tendsto (fun i => z i *
      axial (XY.freeState (temperature betaChi T (u i) (q i))) (2 * ⌊ρ * (u i : ℝ)⌋₊))
      atTop (𝓝 B))
    {b : ℝ} (hb : Real.log (A / B) / ρ < b) :
    ∀ᶠ i in atTop, rate betaChi T m (u i) (q i) < b := by
  let g (i r : ℕ) := axial (XY.freeState (temperature betaChi T (u i) (q i))) r
  let r (i : ℕ) := ⌊ρ * (u i : ℝ)⌋₊
  have hr : Tendsto (fun i => g i (2 * r i) / g i (r i)) atTop (𝓝 (B / A)) := by
    refine (hfar.div hnear hA.ne').congr' ?_
    filter_upwards [hnear.eventually_ne hA.ne'] with i hi
    exact mul_div_mul_left _ _ (left_ne_zero_of_mul hi)
  refine Ring.eventually_rate_lt hu (div_pos hB hA) zero_lt_one zero_lt_one hρ
    (fun _ hx => hr.eventually_const_lt hx) ?_ (by simpa only [one_div_div, one_mul] using hb)
  obtain ⟨ht,hle⟩ := tendsto_nhdsWithin_iff.mp (tendsto_temperature_left hT hu hq)
  filter_upwards [ht.eventually_const_lt NonGaussian.Threshold.betaChi_pos, hle] with i hi hi'
  simpa only [one_mul, neg_one_mul] using
    axial_ratio_le_exp (β := temperature betaChi T (u i) (q i)) ⟨hi,hi'⟩ (r i)

/-- A single pair of axial limits at dose `L` controls every smaller dose
simultaneously. The starting index is independent of the dose. -/
theorem uniform_rate_upper_of_axial (hT : Tendsto T atTop atTop) (hu : Tendsto u atTop atTop)
    (hL : 0 ≤ L) (hρ : 0 < ρ) {z : ℕ → ℝ} (hA : 0 < A) (hB : 0 < B)
    (hnear : Tendsto (fun i => z i *
      axial (XY.freeState (temperature betaChi T (u i) L)) ⌊ρ * (u i : ℝ)⌋₊)
      atTop (𝓝 A))
    (hfar : Tendsto (fun i => z i *
      axial (XY.freeState (temperature betaChi T (u i) L)) (2 * ⌊ρ * (u i : ℝ)⌋₊))
      atTop (𝓝 B))
    {b : ℝ} (hb : Real.log (A / B) / ρ < b) :
    ∀ᶠ i in atTop, ∀ t ∈ Set.Icc 0 L, rate betaChi T m (u i) t < b := by
  have hq : ∀ᶠ _i : ℕ in atTop, L ∈ Set.Icc 0 L := .of_forall fun _ => ⟨hL, le_rfl⟩
  have h := eventually_rate_lt_of_axial (q := fun _ => L) hT hu hq hρ hA hB hnear hfar hb
  obtain ⟨ht,hle⟩ := tendsto_nhdsWithin_iff.mp
    (tendsto_temperature_left (q := fun _ => L) hT hu hq)
  filter_upwards [h, ht.eventually_const_lt NonGaussian.Threshold.betaChi_pos,
    hle, hu.eventually (hT.eventually_gt_atTop 0)] with i hi hpos hle' hT'
  intro t ht
  have hc : temperature betaChi T (u i) L ≤ temperature betaChi T (u i) t :=
    sub_le_sub_left (div_le_div_of_nonneg_right ht.2 hT'.le) _
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (m_antitoneOn_Ioc ⟨hpos, hle'⟩ ⟨hpos.trans_le hc, sub_le_self _ (div_nonneg ht.1 hT'.le)⟩ hc)
    (Nat.cast_nonneg _)) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
