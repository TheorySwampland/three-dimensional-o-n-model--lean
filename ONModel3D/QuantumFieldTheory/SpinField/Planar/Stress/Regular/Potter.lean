module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Moving

/-!
# Comparing the magnetic unit at different scales

Uniform convergence on one doubling interval and a strict gain at its
endpoint control arbitrary relative widths. The finitely many exceptional
integer widths are included without assuming continuity on coarse meshes.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter
open scoped Topology

open MeasureTheory NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ B : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {D : Calibration}

namespace SmallWindow

private theorem compact_interval : IsCompact {t : Spacing | 1 ≤ t.val ∧ t.val ≤ 2} := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  have he : Subtype.val '' {t : Spacing | 1 ≤ t.val ∧ t.val ≤ 2} = Set.Icc (1 : ℝ) 2 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · exact fun hx => ⟨⟨x, zero_lt_one.trans_le hx.1⟩, hx, rfl⟩
  rw [he]
  exact isCompact_Icc

private theorem one_interval (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∀ᶠ a in (atBot : Filter Spacing), ∀ b : Spacing,
      a ≤ b → b.val ≤ 2 * a.val → (z b).val ≤ 2 * (z a).val := by
  have ht := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact compact_interval).mp
    (tendstoLocallyUniformly_magnetic_ratio hν hS h).tendstoLocallyUniformlyOn
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht 1 one_pos] with a ha b hab hba
  let t : Spacing := ⟨b.val / a.val, div_pos b.property a.property⟩
  have ht₁ : 1 ≤ t.val := (one_le_div a.property).mpr hab
  have ht₂ : t.val ≤ 2 := (div_le_iff₀ a.property).mpr hba
  have he : Dilation.mesh t a = b := Subtype.ext (div_mul_cancel₀ _ a.property.ne')
  have hu := ha t ⟨ht₁, ht₂⟩
  rw [he, Real.dist_eq, abs_lt] at hu
  have hp := Real.rpow_le_one_of_one_le_of_nonpos ht₁ (show -Δ ≤ 0 by linarith only [h.lower])
  exact (div_le_iff₀ (z a).property).mp (by linarith only [hu.1, hp])

/-- A lower comparison for fine magnetic units, on the full spacing filter. -/
theorem magnetic_potter (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {q : ℝ} (hq : 0 ≤ q) (hq' : q < Δ) :
    ∀ᶠ b in (atBot : Filter Spacing), ∀ a ≤ b,
      b.val ^ q * (z b).val ≤ (2 ^ q * 2) * (a.val ^ q * (z a).val) := by
  have hs : (2 : ℝ) ^ (-Δ) < (2 : ℝ) ^ (-q) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg hq')
  obtain ⟨d, hd⟩ := eventually_atBot.mp ((one_interval hν hS h).and
    ((tendsto_magnetic_ratio hν hS h ⟨2, two_pos⟩).eventually_le_const hs))
  filter_upwards [eventually_le_atBot d] with b hb a ha
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (b.val / a.val) (one_lt_two (α := ℝ))
  replace hn := (div_lt_iff₀ a.property).mp hn
  induction n generalizing a with
  | zero =>
    rw [pow_zero, one_mul] at hn
    exact (not_lt.mpr ha hn).elim
  | succ n ih =>
    by_cases hba : b.val ≤ 2 * a.val
    · have hx := Real.rpow_le_rpow b.property.le hba hq
      rw [Real.mul_rpow zero_le_two a.property.le] at hx
      exact (mul_le_mul hx ((hd a (ha.trans hb)).1 b ha hba) (z b).property.le
        ((Real.rpow_nonneg b.property.le _).trans hx)).trans_eq (by ring)
    let c := Dilation.mesh ⟨2, two_pos⟩ a
    have hc : c.val = 2 * a.val := rfl
    have hcn : b.val < (2 : ℝ) ^ n * c.val := by rwa [hc, ← mul_assoc, ← pow_succ]
    have hstep : (z c).val / (z a).val ≤ (2 : ℝ) ^ (-q) := (hd a (ha.trans hb)).2
    rw [Real.rpow_neg zero_le_two] at hstep
    have hu := (div_le_iff₀ (z a).property).mp hstep
    refine (ih c (le_of_not_ge hba) hcn).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hc, Real.mul_rpow zero_le_two a.property.le, mul_comm ((2 : ℝ) ^ q), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((le_inv_mul_iff₀ (by positivity : 0 < (2 : ℝ) ^ q)).mp hu)
      (Real.rpow_nonneg a.property.le _)

theorem finite_width_bound (f : ℕ+ → ℝ) (N : ℕ+) :
    ∃ C : ℝ, 0 < C ∧ ∀ R ≤ N, f R ≤ C := by
  have h : (Set.Iic N).Finite := (Set.finite_Iic N.val).preimage PNat.coe_injective.injOn
  obtain ⟨B, hB⟩ := (h.image f).bddAbove
  exact ⟨max 1 B, one_pos.trans_le (le_max_left _ _), fun R hR =>
    (hB (Set.mem_image_of_mem f hR)).trans (le_max_right _ _)⟩

/-- All integer widths are allowed. A finite set of coarse widths contributes
only to the constant, even when the prescribed unit has no coarse regularity. -/
theorem width_unit_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {q : ℝ} (hq : 0 ≤ q) (hq' : q < Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in (atBot : Filter Spacing), ∀ R : ℕ+, a.val * (R.val : ℝ) ≤ 1 →
      (z (inverseWidth R)).val ≤ C * (a.val * (R.val : ℝ)) ^ q * (z a).val := by
  let A (b : Spacing) := b.val ^ q * (z b).val
  have hA (b : Spacing) : 0 < A b := mul_pos (Real.rpow_pos_of_pos b.property _) (z b).property
  let H := (2 : ℝ) ^ q * 2
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_inverseWidth.eventually
    (magnetic_potter hν hS h hq hq'))
  obtain ⟨J, hJ, hj⟩ := finite_width_bound (fun R => A (inverseWidth R)) N
  let C := max H (J / A (inverseWidth N) * H)
  refine ⟨C, hH.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [eventually_le_atBot (inverseWidth N)] with a ha R hR
  have hr : 0 < (R.val : ℝ) := Nat.cast_pos.mpr R.pos
  have hw : A (inverseWidth R) ≤ C * A a := by
    rcases le_total N R with hn | hn
    · have he : a ≤ inverseWidth R := by
        change a.val ≤ (R.val : ℝ)⁻¹
        rw [← one_div]
        exact (le_div_iff₀ hr).mpr hR
      exact (hN R hn a he).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hA a).le)
    have hb : A (inverseWidth N) ≤ H * A a := hN N le_rfl a ha
    refine (hj R hn).trans ?_
    calc
      J = J / A (inverseWidth N) * A (inverseWidth N) :=
        (div_mul_cancel₀ _ (hA _).ne').symm
      _ ≤ J / A (inverseWidth N) * (H * A a) :=
        mul_le_mul_of_nonneg_left hb (div_pos hJ (hA _)).le
      _ ≤ C * A a := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hA _).le
  change ((R.val : ℝ)⁻¹) ^ q * (z (inverseWidth R)).val ≤ C * (a.val ^ q * (z a).val) at hw
  rw [Real.inv_rpow hr.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hr _)] at hw
  rw [Real.mul_rpow a.property.le hr.le]
  exact hw.trans_eq (by ring)

end SmallWindow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
