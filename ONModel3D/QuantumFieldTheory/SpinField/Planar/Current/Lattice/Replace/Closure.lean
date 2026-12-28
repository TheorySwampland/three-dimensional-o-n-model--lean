module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace.Quiet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Low

/-!
# Bond minus pair disappears at large scale ratios

Suppose the scaled prediction exceeds a bound at some ratio, for
arbitrarily large pairs. Take the least such ratio. After division by
the bound the error is a local source of degree two which is invisible
to all magnetic words, and its prediction does not vanish. This is
impossible below the four-arm exponent. The same argument with a fixed
constant then shows that the scaled prediction tends to zero.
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
open Stress.Fixed.Gap (Quiet magneticTests PointSource Fourth TailControl fraction_grows)
open Stress.Fixed.Construction.Displacement.Report (SingleBox)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {G : Mixed}
    {i : Fin 3} {q k : ℕ}
    {α C ε : ℝ} {m₀ : ℕ}

/-- The prediction of the error at ratio m, times the squared radius. -/
def cost (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : ℝ) (i : Fin 3) (q m : ℕ) : ℝ :=
  ((m * q : ℕ) : ℝ) ^ 2 * prediction (error ν B i q) (m * q)

theorem cost_nonneg (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : ℝ) (i : Fin 3)
    (q m : ℕ) : 0 ≤ cost ν B i q m := mul_nonneg (sq_nonneg _) (prediction_nonneg _ _)

/-- A source at ratio m with a factor c. -/
structure Escape (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing) (B : ℝ)
    (i : Fin 3) (m₀ : ℕ) (C ε : ℝ) (J : ℕ) where
  m : ℕ
  q : ℕ
  c : ℝ
  ratio : J + 1 ≤ m
  large : J + 1 ≤ q
  nonneg : 0 ≤ c
  le_one : c ≤ 1
  below : ∀ m', m₀ ≤ m' → m' < m → c * cost ν B i q m' ≤ C
  quiet : Quiet ν (magneticTests z) (J + 1) (m * q)
    ((((m * q : ℕ) : ℝ) ^ 2) • error ν B i q) (1 / ((J : ℝ) + 1))
  above : ε < c * cost ν B i q m

variable (E : ∀ J, Escape ν z B i m₀ C ε J)

/-- The scales of the test words. -/
def scale (J : ℕ) : ℕ := (E J).m * (E J).q

/-- The errors in the units of their test scale. -/
def source : PointSource (scale E) where
  X J := ((E J).c * ((((E J).m * (E J).q : ℕ) : ℝ) ^ 2)) • error ν B i (E J).q
  r J := (E J).q
  bounded J := (error_bounded ν B i _).smul _
  support J := by
    have h := error_local ν B i ((Nat.le_add_left 1 J).trans (E J).large)
    intro σ τ hs
    simp only [Pi.smul_apply, h hs]
  shrinks N := by
    filter_upwards [eventually_ge_atTop N] with J hJ
    exact Nat.mul_le_mul_right _ ((hJ.trans (Nat.le_succ J)).trans (E J).ratio)

theorem scale_atTop : Tendsto (scale E) atTop atTop := by
  refine tendsto_atTop_mono (fun J => ?_) tendsto_id
  exact ((Nat.le_succ J).trans (E J).ratio).trans
    (Nat.le_mul_of_pos_right _ ((Nat.succ_pos J).trans_le (E J).large))

theorem source_prediction (J k : ℕ) : prediction ((source E).X J) k =
    (E J).c * ((scale E J : ℕ) : ℝ) ^ 2 * prediction (error ν B i (E J).q) k := by
  change prediction (_ • _) _ = _
  rw [prediction_smul, abs_of_nonneg (mul_nonneg (E J).nonneg (sq_nonneg _))]
  rfl

theorem source_degree (ht : BoundedTwist) (hC : 0 < C) : (source E).Degree 2 := by
  obtain ⟨D, hD, hcomp⟩ := predictionComparison ht
  refine ⟨D * (4 * C), by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
    with u hu hu1
  have hu : 0 < u := hu
  have hu1 : u < 1 := hu1
  have hq (J : ℕ) : 1 ≤ (E J).q := (Nat.le_add_left 1 J).trans (E J).large
  have hm : Tendsto (fun J => (E J).m) atTop atTop :=
    tendsto_atTop_mono (fun J => (Nat.le_succ J).trans (E J).ratio) tendsto_id
  have hf : Tendsto (fun J => ⌊u * ((E J).m : ℝ)⌋₊) atTop atTop := fraction_grows hm hu
  have hr : Tendsto (fun J => ⌊u * ((E J).m : ℝ)⌋₊ * (E J).q) atTop atTop :=
    tendsto_atTop_mono (fun J => Nat.le_mul_of_pos_right _ (hq J)) hf
  have hum : Tendsto (fun J => u * ((E J).m : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hm).const_mul_atTop hu
  filter_upwards [hr.eventually hcomp, hum.eventually_ge_atTop 2,
    hf.eventually_ge_atTop (max m₀ 1)] with J hc h2 hm'
  let k := ⌊u * ((E J).m : ℝ)⌋₊
  have hmpos : (0 : ℝ) < (E J).m := by
    exact_mod_cast (Nat.succ_pos J).trans_le (E J).ratio
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hm'
  have hkm : k < (E J).m := by
    rw [Nat.floor_lt (by positivity)]
    exact mul_lt_of_lt_one_left hmpos hu1
  have hfl : (k : ℝ) ≤ u * (E J).m := Nat.floor_le (by positivity)
  have hhalf : u * (E J).m ≤ 2 * k := by
    have := Nat.lt_floor_add_one (u * ((E J).m : ℝ))
    change u * ((E J).m : ℝ) < (k : ℝ) + 1 at this
    linarith
  have hle : k * (E J).q ≤ ⌊u * ((scale E J : ℕ) : ℝ)⌋₊ := by
    apply Nat.le_floor
    rw [scale]
    push_cast
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hfl (Nat.cast_nonneg _)
  have hbox : DependsOn (error ν B i (E J).q) (box (k * (E J).q) : Set Site) :=
    dependsOn_box_mono (Nat.le_mul_of_pos_left _ hk1) (error_local ν B i (hq J))
  have hp := hc _ (error_bounded ν B i (E J).q) hbox _ hle
  have hb := (E J).below k ((le_max_left _ _).trans hm') hkm
  let P := prediction (error ν B i (E J).q) (k * (E J).q)
  have hP : 0 ≤ P := prediction_nonneg _ _
  have hsq : (u * ((scale E J : ℕ) : ℝ)) ^ 2 ≤ 4 * (((k * (E J).q : ℕ) : ℝ)) ^ 2 := by
    rw [show (4 : ℝ) * (((k * (E J).q : ℕ) : ℝ)) ^ 2 = (2 * (((k * (E J).q : ℕ) : ℝ))) ^ 2 by ring]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [scale]
    push_cast
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg _)
  have hc0 := (E J).nonneg
  rw [source_prediction, Real.rpow_neg hu.le, Real.rpow_two]
  calc
    _ ≤ (E J).c * ((scale E J : ℕ) : ℝ) ^ 2 * (D * P) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = D * ((E J).c * P) * (u * ((scale E J : ℕ) : ℝ)) ^ 2 * (u ^ 2)⁻¹ := by
      field_simp
    _ ≤ D * ((E J).c * P) * (4 * (((k * (E J).q : ℕ) : ℝ)) ^ 2) * (u ^ 2)⁻¹ := by
      gcongr
    _ = D * (4 * ((E J).c * cost ν B i (E J).q k)) * (u ^ 2)⁻¹ := by
      unfold cost P
      ring
    _ ≤ _ := by gcongr

theorem source_invisible : (source E).Invisible ν (magneticTests z) := by
  intro m d hd
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hd,
    eventually_ge_atTop m] with J hJ hm
  have hq := ((E J).quiet.mono (r := m) (by omega) le_rfl).smul (E J).c
  rw [smul_smul] at hq
  refine hq.mono le_rfl ?_
  rw [abs_of_nonneg (E J).nonneg]
  exact (mul_le_of_le_one_left (by positivity) (E J).le_one).trans hJ

theorem no_escape (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hs : SingleBox ν)
    (hα : 2 < α) (h4 : Fourth ν α) (hc : TailControl ν α) (hC : 0 < C) (hε : 0 < ε) :
    ¬ ∀ J, Nonempty (Escape ν z B i m₀ C ε J) := by
  intro hE
  let E := fun J => (hE J).some
  have hn := scale_atTop E
  have hd := source_degree E ht hC
  have hsil : (source E).Silent ν := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact Gap.Low.vacuum_zero hν hS h ht hs hc (by linarith) hα hn hd (source_invisible E) hu
  have hz := h4.prediction_zero (by linarith) hα hn hd hsil one_pos
  simp only [one_mul, Nat.floor_natCast] at hz
  obtain ⟨J, hJ⟩ := (hz.eventually_lt_const hε).exists
  rw [source_prediction, mul_assoc] at hJ
  exact (E J).above.not_gt hJ

/-- Bounds at a finite range of ratios come from the two separate parts. -/
theorem cost_start (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (B : ℝ) (i : Fin 3)
    (N : ℕ) : ∃ L : ℝ, 0 < L ∧ ∀ᶠ q : ℕ in atTop, ∀ m, 2 ≤ m → m ≤ N → cost ν B i q m ≤ L := by
  obtain ⟨A, hA, ha⟩ := split_start hν hS h ht B
  obtain ⟨b, hb, hp⟩ := Lattice.Bound.boundedPrediction hν ht
  refine ⟨b + (N : ℝ) ^ 2 * A, by positivity, ha.mono fun q hq m h2 hm => ?_⟩
  have h₁ := PointSplitting.prediction_sub_le (atom_local i).bounded (split_bounded ν B i q) (m * q)
  have h₂ := hp (m * q) (m * q) le_rfl i
  have h₃ := hq i (m * q) (Nat.mul_le_mul_right q h2)
  have hN : (m : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm) 2
  calc
    _ ≤ ((m * q : ℕ) : ℝ) ^ 2 * (prediction (atom i) (m * q) + prediction (split ν B i q) (m * q)) :=
      mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
    _ = ((m * q : ℕ) : ℝ) ^ 2 * prediction (atom i) (m * q) +
        (m : ℝ) ^ 2 * ((q : ℝ) ^ 2 * prediction (split ν B i q) (m * q)) := by
      push_cast
      ring
    _ ≤ _ := add_le_add h₂ (mul_le_mul hN h₃
      (mul_nonneg (sq_nonneg _) (prediction_nonneg _ _)) (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace
end
