module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Final

/-! Each dyadic record needs the uniform field estimate only in
sufficiently large volumes. The annulus stays fixed while we choose
one volume handling all the records used at its inner endpoint. -/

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

open Prediction (Probe)
open Stress.Fixed (prediction IsScalarProbe)
open Weak (OnPeak sample)
open Remote (Uniform)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {K M : ℝ} {L : ℕ}

theorem tested (hL : 1 ≤ L)
    (hp : ∀ i : ℕ, Weak.Peak betaChi i → M < Weak.quotient betaChi (2^i) →
      ∀ᶠ N in atTop, Uniform betaChi_pos.le K N L (2^i))
    (hl : 1 ≤ l) (hm : 16*l ≤ m) :
    ∀ᶠ N : ℕ in atTop, OnPeak (graph m N) (mergedPos l N) (sample N) none
      ((left l N).image some) betaChi K M (4*L) l := by
  have he : ∀ᶠ N in atTop, ∀ i ≤ l, Weak.Peak betaChi i →
      M < Weak.quotient betaChi (2^i) → Uniform betaChi_pos.le K N L (2^i) := by
    refine (eventually_all_finite (Set.finite_Iic l)).mpr fun i _ => ?_
    by_cases h : Weak.Peak betaChi i ∧ M < Weak.quotient betaChi (2^i)
    · exact (hp i h.1 h.2).mono fun _ hu _ _ => hu
    exact Eventually.of_forall fun _ ha hb => (h ⟨ha,hb⟩).elim
  filter_upwards [he,eventually_ge_atTop (44*m)] with N hN hN' i hi h₁ h₂
  have hu : i ≤ l :=
    (Nat.lt_two_pow_self (n := i)).le.trans ((Nat.le_mul_of_pos_left _
      (show 0 < 4*L by omega)).trans hi)
  exact exterior_trial (hN i hu h₁ h₂) hl (by rwa [← mul_assoc]) hm hN'

theorem uniform_harmonic (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hK : 0 ≤ K) (hM : 0 ≤ M) (hL : 1 ≤ L)
    (hp : ∀ i : ℕ, Weak.Peak betaChi i → M < Weak.quotient betaChi (2^i) →
      ∀ᶠ N in atTop, Uniform betaChi_pos.le K N L (2^i)) :
    ∃ C > (0:ℝ), ∀ l m n : ℕ, 1 ≤ l → l ≤ m →
      score l m n ≤ C * (magnet ν m / magnet ν l) := by
  obtain ⟨H,hH,hr⟩ := remote ht
  have hH' := zero_lt_one.trans_le hH
  obtain ⟨P,hP⟩ := exists_nat_gt (H^2 * slidingConstant)
  let u := max (max (4*L) 16) P
  have hu : 16 ≤ u := (le_max_right ..).trans (le_max_left ..)
  have hL' : 4*L ≤ u := (le_max_left ..).trans (le_max_left ..)
  have hc : H^2 * slidingConstant ≤ u := hP.le.trans (Nat.cast_le.mpr (le_max_right ..))
  refine ⟨max 64 (Weak.bound H K M u * 7^3 * H), by positivity, ?_⟩
  intro l m n hl hm
  have hv := div_pos (magnet_pos hν (hl.trans hm)) (magnet_pos hν hl)
  rcases le_total m (16*l) with hs|hs
  · exact (score_short hν hl hm hs _).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) hv.le)
  obtain ⟨N,hn,hN,hp'⟩ :=
    ((eventually_ge_atTop n).and ((eventually_ge_atTop (4*m)).and (tested hL hp hl hs))).exists
  refine (score_mono l m hn).trans ?_
  exact (hr.score_le hH' hK hM hu hc hν hl hs (by omega : 3*l ≤ N) (hp'.weaken hL')).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) hv.le)

theorem transfer_of_uniform (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hK : 0 ≤ K) (hM : 0 ≤ M) (hL : 1 ≤ L)
    (hp : ∀ i : ℕ, Weak.Peak betaChi i → M < Weak.quotient betaChi (2^i) →
      ∀ᶠ N in atTop, Uniform betaChi_pos.le K N L (2^i)) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧
      ∀ l m, k ≤ l → l ≤ m → ∀ Y : Probe, IsScalarProbe Y →
        DependsOn Y (box (l/2) : Set Site) → ∀ x ∈ box (l/2), ∀ i : Fin 2,
        prediction (fun σ => Y σ * (σ x).val i) m ≤
          C * (magnet ν m / magnet ν l) * prediction (fun σ => Y σ * (σ x).val i) l := by
  obtain ⟨C,hC,h⟩ := uniform_harmonic hν ht hK hM hL hp
  exact transfer_of_harmonic hν ht ⟨C,hC,(eventually_ge_atTop 1).mono fun l hl m => h l m (4*m) hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Stress.Fixed (Observable prediction IsScalarProbe)
open Thermal.Dose.Transport (magnet)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {K M : ℝ} {L : ℕ}

/-- The common susceptibility record estimate suffices for the vector channel. -/
theorem Peaks.vector (h : Peaks K M L) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hK : 0 ≤ K) (hM : 0 ≤ M) (hL : 1 ≤ L) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧
      ∀ l m, k ≤ l → l ≤ m → ∀ Y : Observable, IsScalarProbe Y →
        DependsOn Y (box (l/2) : Set Site) → ∀ x ∈ box (l/2), ∀ i : Fin 2,
        prediction (fun σ => Y σ * (σ x).val i) m ≤
          C * (magnet ν m / magnet ν l) * prediction (fun σ => Y σ * (σ x).val i) l :=
  Exclusion.Wall.Response.Vector.transfer_of_uniform hν ht hK hM hL
    (h ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
