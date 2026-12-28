module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Belt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Constant

/-! The actual lattice form of `temperature/window.md` (4).
The constants are fixed before varying the width and the maximal dose.
Only the start of the eventual bounds may depend on the dose interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram NonGaussian
open NonGaussian.Threshold (betaChi_pos)

variable {T : ℕ → ℝ} {u : ℕ → ℕ}

/-- The homogeneous axial mass is antitone in inverse temperature, so a
common cap for individual doses also works simultaneously on each bounded
interval, including dose zero. -/
theorem Capped.uniform (h : Capped betaChi T m u)
    (hT : Tendsto (fun i => T (u i)) atTop atTop) :
    ∃ D : ℝ, ∀ Q : ℝ, ∀ᶠ i in atTop, ∀ q ∈ Set.Icc 0 Q, rate betaChi T m (u i) q ≤ D := by
  obtain ⟨D, hd⟩ := h
  refine ⟨D, fun Q => ?_⟩
  let L := max Q 1
  have hl : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [hd L hl, Ring.eventually_band betaChi_pos hT L] with i hi hb
  intro q hq
  obtain ⟨ha, hle, hc⟩ := hb q ⟨hq.1, hq.2.trans (le_max_left _ _)⟩
  have hpos := (half_pos betaChi_pos).trans_le ha
  exact (mul_le_mul_of_nonneg_left
    (m_antitoneOn_Ioc ⟨hpos, hle.trans hc⟩ ⟨hpos.trans_le hle, hc⟩ hle)
    (Nat.cast_nonneg (u i))).trans hi

namespace Ring.Lattice

variable {B K : ℕ} {p C A c d : ℝ} {ι : Type*} {l : Filter ι} [l.NeBot] {j : ι → ℕ}

/-- The magnetic probe at fixed dose. The field law in the ring is the
finite tilt of the critical free state, with the two critical endpoint units. -/
def probe (B K : ℕ) (T : ℕ → ℝ) (u : ℕ → ℕ) (q : ℝ) (i : ℕ) : ℝ :=
  Exclusion.pairing id
    (state K (radius B K (u i)) (temperature betaChi T (u i) q)) (inner B K) (u i)

/-- The dose-independent conclusion of (7) for the actual band. -/
theorem capped (hB : 8 < B) (hK : 256 ≤ K) (hp : 0 < p)
    (hreg : ∀ r, Charge.Regular (boxSum (XY.freeState betaChi)) p C r)
    (hA : 0 < A) (ht : Transfer K A) (hu : Tendsto u atTop atTop)
    (hT : Tendsto (fun i => T (u i)) atTop atTop)
    (hj : Tendsto j l atTop) (hc : 0 < c)
    (hw : ∀ Q > 0, Wall l j (c * inner B K ^ d) (probe B K T u Q)) :
    Capped betaChi T m u := by
  let v := belt hB hK hp hreg hA ht (s := id) measurable_id
    (fun n b => state K (radius B K n) b) (fun _ _ _ => Measure.map_id)
  exact v.window.capped betaChi_pos hu hT hj hc hw

/-- Te7 with constants chosen before both the ring geometry and the
dose interval. The lower comparison needs just one wall estimate for
the largest dose in the interval, on the charge's own realizing filter. -/
theorem uniform (hB : 8 < B) (hp : 0 < p)
    (hreg : ∀ r, Charge.Regular (boxSum (XY.freeState betaChi)) p C r)
    (hA : 0 < A) (hc : 0 < c) (d : ℝ) :
    ∃ c₀ > (0 : ℝ), ∃ C₀ > (0 : ℝ), ∀ K : ℕ, 256 ≤ K → Transfer K A →
      Tendsto u atTop atTop → Tendsto (fun i => T (u i)) atTop atTop →
      Tendsto j l atTop → ∀ Q : ℝ,
      Wall l j (c * inner B K ^ d) (probe B K T u Q) →
      ∀ q : ℕ → ℝ, (∀ᶠ i in atTop, q i ∈ Set.Icc 0 Q) →
      c₀ * (K : ℝ) ^ (-d) ≤
        liminf (fun i => wired K (radius B K (u i)) (temperature betaChi T (u i) (q i)) 4) atTop ∧
      c₀ ^ (1 / 4 : ℝ) * (K : ℝ) ^ (-d / 4) ≤
        liminf (fun i => wired K (radius B K (u i)) (temperature betaChi T (u i) (q i)) 1) atTop ∧
      limsup (fun i => rate betaChi T m (u i) (q i)) atTop ≤
        (C₀ + 4 * Real.log (patches K) + d * Real.log K) /
          (4 * ((K : ℝ) - 21) * width B K) := by
  let M := (uniform_eighth hp hreg).choose
  have hM : 0 < M := (uniform_eighth hp hreg).choose_spec.1
  refine ⟨amplitude B c d M, amplitude_pos hB hc hM, offset B c d M A, offset_pos, ?_⟩
  intro K hK ht hu hT hj Q hw q hq
  let v := belt hB hK hp hreg hA ht (s := id) measurable_id
    (fun n b => state K (radius B K n) b) (fun _ _ _ => Measure.map_id)
  have hm : ∀ᶠ i in atTop, 0 ≤ rate betaChi T m (u i) (q i) := by
    filter_upwards [eventually_band betaChi_pos hT Q, hq] with i hi hi'
    obtain ⟨ha, hle, hb⟩ := hi _ hi'
    exact mul_nonneg (Nat.cast_nonneg _)
      (m_nonneg ⟨(half_pos betaChi_pos).trans_le (ha.trans hle), hb⟩)
  exact v.window.expanded betaChi_pos hu hT hj hc hw hq (isBoundedUnder_of_eventually_ge hm)

end Ring.Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
