module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Mean

/-! The charge-one transfer on the original lattice. At bounded
aspect ratio use monotonicity of the susceptibility. On the long
annulus only the ordinary one-root field trial is required. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph response response_comm)
open Ring.Patch (oneRoot fixed tau_eq_fixed)
open Length
open Length.Weak (left mem_left mergedPos center_norm)
open Thermal.Dose.Transport (magnet magnet_pos)

variable {l m N : ℕ} {H : ℝ}

open Stress.Fixed (prediction IsScalarProbe prediction_nonneg)
open Prediction (Probe)
open Length.Weak (OnPeak sample)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {K M : ℝ} {L : ℕ}

/-- The test is on the graph with the actual outer wall collapsed.
It is needed only on scales selected by the susceptibility record. -/
theorem harmonic (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hp : ∀ᶠ l : ℕ in atTop, ∀ m : ℕ, 16*l ≤ m →
      OnPeak (graph m (4*m)) (mergedPos l (4*m)) (sample (4*m)) none
        ((left l (4*m)).image some) betaChi K M L l) :
    ∃ C > (0:ℝ), ∀ᶠ l : ℕ in atTop, ∀ m, l ≤ m →
      score l m (4*m) ≤ C * (magnet ν m / magnet ν l) := by
  obtain ⟨H,hH,hr⟩ := remote ht
  have hH' := zero_lt_one.trans_le hH
  obtain ⟨N,hN⟩ := exists_nat_gt (H^2 * slidingConstant)
  let u := max (max L 16) N
  have hu : 16 ≤ u := (le_max_right ..).trans (le_max_left ..)
  have hL : L ≤ u := (le_max_left ..).trans (le_max_left ..)
  have hc : H^2 * slidingConstant ≤ u := hN.le.trans (Nat.cast_le.mpr (le_max_right ..))
  refine ⟨max 64 (Weak.bound H K M u * 7^3 * H), by positivity, ?_⟩
  filter_upwards [hp, eventually_ge_atTop 1] with l hw hl m hm
  have hp' := div_pos (magnet_pos hν (hl.trans hm)) (magnet_pos hν hl)
  rcases le_total m (16*l) with hs|hs
  · exact (score_short hν hl hm hs _).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) hp'.le)
  exact (hr.score_le hH' hK hM hu hc hν hl hs (by omega : 3*l ≤ 4*m)
    ((hw m hs).weaken hL)).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hp'.le)

theorem transfer_of_harmonic (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist)
    (hw : ∃ C > (0:ℝ), ∀ᶠ l : ℕ in atTop, ∀ m, l ≤ m →
      score l m (4*m) ≤ C * (magnet ν m / magnet ν l)) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧
      ∀ l m, k ≤ l → l ≤ m → ∀ Y : Probe, IsScalarProbe Y →
        DependsOn Y (box (l/2) : Set Site) → ∀ x ∈ box (l/2), ∀ i : Fin 2,
        prediction (fun σ => Y σ * (σ x).val i) m ≤
          C * (magnet ν m / magnet ν l) * prediction (fun σ => Y σ * (σ x).val i) l := by
  obtain ⟨C,hC,hp⟩ := hw
  obtain ⟨B,hB,hc⟩ := Prediction.pin ht
  obtain ⟨k,hk⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and hp)
  refine ⟨k,max 1 (C*(2*B)),by positivity,?_⟩
  intro l m hl hm Y hY hs x hx i
  obtain ⟨ht',hp'⟩ := hk l hl
  have hz := magnet_pos hν ht'
  have hz' := magnet_pos hν (ht'.trans_le hm)
  have hb := prediction_nonneg (leg Y x i) l
  rcases hm.eq_or_lt with rfl|hm
  · rw [div_self hz.ne',mul_one]
    exact le_mul_of_one_le_left hb (le_max_left ..)
  refine (wired_bound hB (hc l ht') hY hs hx ht' hm i).trans ?_
  refine (mul_le_mul_of_nonneg_right (hp' m hm.le) (mul_nonneg (by positivity) hb)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 (C*(2*B))) (div_pos hz' hz).le) hb)
  unfold leg
  ring

theorem transfer (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hp : ∀ᶠ l : ℕ in atTop, ∀ m : ℕ, 16*l ≤ m →
      OnPeak (graph m (4*m)) (mergedPos l (4*m)) (sample (4*m)) none
        ((left l (4*m)).image some) betaChi K M L l) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧
      ∀ l m, k ≤ l → l ≤ m → ∀ Y : Probe, IsScalarProbe Y →
        DependsOn Y (box (l/2) : Set Site) → ∀ x ∈ box (l/2), ∀ i : Fin 2,
        prediction (fun σ => Y σ * (σ x).val i) m ≤
          C * (magnet ν m / magnet ν l) * prediction (fun σ => Y σ * (σ x).val i) l :=
  transfer_of_harmonic hν ht (harmonic hν ht hK hM hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector
