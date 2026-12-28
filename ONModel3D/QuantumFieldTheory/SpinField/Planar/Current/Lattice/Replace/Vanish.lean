module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace.Closure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Result

/-!
# The bond is recovered at large ratios

First the scaled prediction of the error is bounded at every ratio.
Then it is small at every large ratio. In both statements the lattice
is refined at a fixed ratio before the ratio grows.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Fixed.Gap.Screen.Flow (atom atom_local BoundedPrediction)
open PointSplitting (displacement reach)
open scoped Topology
open Stress.Fixed.Gap (Quiet magneticTests Fourth TailControl fourthAndTail)
open Stress.Fixed.Construction.Displacement.Report (SingleBox)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {G : Mixed}
    {i : Fin 3} {q k : ℕ}
    {ε : ℝ}

theorem cost_bounded (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hs : SingleBox ν)
    (hA : SingleAgrees ν z G) (hG : ExtendsSpin K G)
    (hU : Multiple.HasUniformSplitting G Δ B) (i : Fin 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ m, 2 ≤ m → ∀ᶠ q : ℕ in atTop, cost ν B i q m ≤ C := by
  classical
  obtain ⟨α, hα, h4, hc⟩ := fourthAndTail hν ht
  by_contra hn
  push Not at hn
  refine no_escape (m₀ := 2) (i := i) (B := B) hν hS h ht hs hα h4 hc one_pos one_half_pos
    fun J => ?_
  have hJ : (0 : ℝ) < 1 / ((J : ℝ) + 1) := by positivity
  obtain ⟨N, hN⟩ := error_quiet hν hS h ht hA hG hU i (J + 1) (Nat.le_add_left 1 J) hJ
  obtain ⟨L, hL, hl⟩ := cost_start hν hS h ht B i (N + J + 2)
  have hL1 : (0 : ℝ) < L + 1 := by positivity
  have hex := hn (L + 1) hL1
  let m := Nat.find hex
  obtain ⟨hm2, hbad⟩ : 2 ≤ m ∧ ¬∀ᶠ q : ℕ in atTop, cost ν B i q m ≤ L + 1 :=
    ⟨(Nat.find_spec hex).1, by simpa only [not_eventually, not_le] using (Nat.find_spec hex).2⟩
  have hlarge : N + J + 2 < m := by
    by_contra hle
    exact hbad (hl.mono fun q hq => (hq m hm2 (not_lt.mp hle)).trans (by linarith))
  have hbelow : ∀ᶠ q : ℕ in atTop, ∀ m' ∈ Set.Iio m, 2 ≤ m' → cost ν B i q m' ≤ L + 1 := by
    refine (eventually_all_finite (Set.finite_Iio m)).mpr fun m' hm' => ?_
    by_cases h2 : 2 ≤ m'
    · have hf := Nat.find_min hex hm'
      have he : ∀ᶠ q : ℕ in atTop, cost ν B i q m' ≤ L + 1 := by
        by_contra hne
        exact hf ⟨h2, by simpa only [not_eventually, not_le] using hne⟩
      exact he.mono fun _ hq _ => hq
    · exact Eventually.of_forall fun _ h2' => absurd h2' h2
  obtain ⟨q, hq, hb, hqu, hqJ⟩ := ((not_eventually.mp hbad).and_eventually
    (hbelow.and ((hN m (by omega)).and (eventually_ge_atTop (J + 1))))).exists
  have hq := not_le.mp hq
  refine ⟨⟨m, q, (L + 1)⁻¹, by omega, hqJ, by positivity,
    inv_le_one_of_one_le₀ (by linarith), fun m' h2 hm' => ?_, hqu, ?_⟩⟩
  · rw [inv_mul_le_iff₀ hL1, mul_one]
    exact hb m' hm' h2
  · rw [lt_inv_mul_iff₀ hL1]
    linarith

/-- The mesh limit is taken first, at each fixed large ratio. -/
theorem cost_vanishes (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hs : SingleBox ν)
    (hA : SingleAgrees ν z G) (hG : ExtendsSpin K G)
    (hU : Multiple.HasUniformSplitting G Δ B) (i : Fin 3) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m, N ≤ m → ∀ᶠ q : ℕ in atTop, cost ν B i q m ≤ ε := by
  obtain ⟨α, hα, h4, hc⟩ := fourthAndTail hν ht
  obtain ⟨C, hC, hb⟩ := cost_bounded hν hS h ht hs hA hG hU i
  by_contra hn
  push Not at hn
  refine no_escape (m₀ := 2) (i := i) (B := B) hν hS h ht hs hα h4 hc hC hε fun J => ?_
  have hJ : (0 : ℝ) < 1 / ((J : ℝ) + 1) := by positivity
  obtain ⟨N, hN⟩ := error_quiet hν hS h ht hA hG hU i (J + 1) (Nat.le_add_left 1 J) hJ
  obtain ⟨m, hm, hbad⟩ := hn (N + J + 2)
  have hbelow : ∀ᶠ q : ℕ in atTop, ∀ m' ∈ Set.Iio m, 2 ≤ m' → cost ν B i q m' ≤ C := by
    refine (eventually_all_finite (Set.finite_Iio m)).mpr fun m' _ => ?_
    by_cases h2 : 2 ≤ m'
    · exact (hb m' h2).mono fun _ hq _ => hq
    · exact Eventually.of_forall fun _ h2' => absurd h2' h2
  obtain ⟨q, hq, hb', hqu, hqJ⟩ := (hbad.and_eventually
    (hbelow.and ((hN m (by omega)).and (eventually_ge_atTop (J + 1))))).exists
  exact ⟨⟨m, q, 1, by omega, hqJ, zero_le_one, le_rfl,
    fun m' h2 hm' => (one_mul _).trans_le (hb' m' hm' h2), hqu, by rwa [one_mul]⟩⟩

/-- The half-width can be the integer part of any large radius divided by m. -/
theorem prediction_vanishes (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hs : SingleBox ν)
    (hA : SingleAgrees ν z G) (hG : ExtendsSpin K G)
    (hU : Multiple.HasUniformSplitting G Δ B) (i : Fin 3) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m, N ≤ m → ∀ᶠ r : ℕ in atTop,
      (r : ℝ) ^ 2 * prediction (error ν B i (r / m)) r ≤ ε := by
  obtain ⟨D, hD, hcomp⟩ := predictionComparison ht
  obtain ⟨N, hN⟩ := cost_vanishes hν hS h ht hs hA hG hU i
    (show 0 < ε / (4 * D) by positivity)
  refine ⟨N + 1, fun m hm => ?_⟩
  have hm0 : 0 < m := by omega
  have hdiv : Tendsto (fun r : ℕ => r / m) atTop atTop := Nat.tendsto_div_const_atTop hm0.ne'
  have hmul : Tendsto (fun r : ℕ => m * (r / m)) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_mul_of_pos_left _ hm0) hdiv
  filter_upwards [hdiv.eventually (hN m (by omega)), hmul.eventually hcomp,
    hdiv.eventually_ge_atTop 1] with r hr hc hq
  let q := r / m
  have hle : m * q ≤ r := Nat.mul_div_le r m
  have hlt : r ≤ 2 * (m * q) := by
    have h₁ := Nat.div_add_mod r m
    have h₂ := Nat.mod_lt r hm0
    have h₃ : m ≤ m * q := Nat.le_mul_of_pos_right _ hq
    change m * q + r % m = r at h₁
    omega
  have hp := hc _ (error_bounded ν B i q) (dependsOn_box_mono (Nat.le_mul_of_pos_left _ hm0)
    (error_local ν B i hq)) r hle
  have hsq : (r : ℝ) ^ 2 ≤ 4 * ((m * q : ℕ) : ℝ) ^ 2 := by
    rw [show (4 : ℝ) * ((m * q : ℕ) : ℝ) ^ 2 = (2 * ((m * q : ℕ) : ℝ)) ^ 2 by ring]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hlt) 2
  calc
    _ ≤ (4 * ((m * q : ℕ) : ℝ) ^ 2) * (D * prediction (error ν B i q) (m * q)) :=
      mul_le_mul hsq hp (prediction_nonneg _ _) (by positivity)
    _ = 4 * D * cost ν B i q m := by unfold cost; ring
    _ ≤ 4 * D * (ε / (4 * D)) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace
end
