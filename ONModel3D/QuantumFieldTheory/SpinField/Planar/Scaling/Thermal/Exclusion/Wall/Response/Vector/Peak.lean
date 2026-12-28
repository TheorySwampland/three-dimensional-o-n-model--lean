module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Final

/-! Each dyadic record needs the uniform field estimate only in
sufficiently large volumes. The annulus stays fixed while we choose
one volume handling every record and every remote patch at once. -/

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

theorem Face.tested {R : ℕ} (hL : 1 ≤ L)
    (hp : ∀ i : ℕ, Weak.Peak betaChi i → M < Weak.quotient betaChi (2^i) →
      ∀ᶠ N in atTop, Uniform betaChi_pos.le K N L (2^i))
    (hl : 1 ≤ l) (hr : l ≤ R) :
    ∀ᶠ N : ℕ in atTop, ∀ j : Face.Index,
      OnPeak (Face.block (Face.piece R N j)) (mergedPos l N) (sample N) none
      ((left l N).image some) betaChi K M (4*L) l := by
  have he : ∀ᶠ N in atTop, ∀ i ≤ l, Weak.Peak betaChi i →
      M < Weak.quotient betaChi (2^i) → Uniform betaChi_pos.le K N L (2^i) := by
    refine (eventually_all_finite (Set.finite_Iic l)).mpr fun i _ => ?_
    by_cases h : Weak.Peak betaChi i ∧ M < Weak.quotient betaChi (2^i)
    · exact (hp i h.1 h.2).mono fun _ hu _ _ => hu
    exact Eventually.of_forall fun _ ha hb => (h ⟨ha,hb⟩).elim
  filter_upwards [he,eventually_ge_atTop (66*R)] with N hN hN' j i hi h₁ h₂
  have hu : i ≤ l :=
    (Nat.lt_two_pow_self (n := i)).le.trans ((Nat.le_mul_of_pos_left _
      (show 0 < 4*L by omega)).trans hi)
  exact Face.trial (hN i hu h₁ h₂) hl (by rwa [← mul_assoc]) hr hN' j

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
  let A := Weak.bound H K M u * 7^3 * H
  have hA : 0 < A := mul_pos (mul_pos (Weak.bound_pos ..) (by positivity)) hH'
  refine ⟨max 512 (Ring.patches 65 * (A * 512)), by positivity, ?_⟩
  intro l m n hl hm
  have hv := div_pos (magnet_pos hν (hl.trans hm)) (magnet_pos hν hl)
  rcases le_total m (64*l) with hs|hs
  · refine (score_le l m n).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_left ..) hv.le))
    rw [← mul_div_assoc,le_div_iff₀ (magnet_pos hν hl),one_mul]
    exact Face.magnet_le hν hl hm hs
  let R := m/64
  have hr' : l ≤ R := by unfold R; omega
  have hm' : 64*R ≤ m := by unfold R; omega
  have hm'' : m ≤ 64*(64*R) := by unfold R; omega
  obtain ⟨N,hn,hN,hp'⟩ := ((eventually_ge_atTop n).and
    ((eventually_ge_atTop (66*R)).and (Face.tested hL hp hl hr'))).exists
  refine (score_mono l m hn).trans ((Face.split hl hr' hm' N).trans ?_)
  have hm₀ := Face.magnet_le hν (by omega : 1 ≤ 64*R) hm' hm''
  have each (j : Face.Index) :
      Ring.Patch.τ (freeGraph betaChi_pos.le (box N)) (Face.piece R N j) (left l N) ≤
        A * 512 * (magnet ν m / magnet ν l) := by
    refine (Face.estimate hr hH' hK hM hu hc hν hl (by omega : 16*l ≤ 64*R)
      (by omega : 3*l ≤ N) (Face.far (hl.trans hr') N j) ((hp' j).weaken hL')).trans ?_
    rw [mul_assoc A,← mul_div_assoc (512:ℝ)]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hm₀ (magnet_pos hν hl).le) hA.le
  refine (Finset.sum_le_sum (fun j _ => each j)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show (Fintype.card Face.Index : ℝ) = Ring.patches 65 from Ring.Face.card 65,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) hv.le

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
