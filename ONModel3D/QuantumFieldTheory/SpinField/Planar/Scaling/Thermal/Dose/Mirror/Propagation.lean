module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Midpoint

/-! One distant mirror is enough. A strict geometric step towards
the insertion accommodates all integer parts, and the single-mirror
shell theorem then recovers the full free prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror

open Critical Filter MeasureTheory NonGaussian Stress.Fixed
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

namespace Packet

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {d u v : ℝ}
  {n r : ℕ → ℕ} {X : ℕ → Observable}

theorem support (h : Packet ν d n r X) (i : ℕ) :
    DependsOn (X i) (box (r i) : Set Site) :=
  (h.test i).support.mono (Finset.coe_subset.mpr (Cut.box_subset (Nat.div_le_self _ _)))

theorem bounded (h : Packet ν d n r X)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hu : 0 < u) (hu' : u ≤ 10) :
    ∃ B : ℝ, ∀ᶠ i in atTop, reflection ν (X i) ⌊u / 2 * n i⌋₊ ≤ B := by
  obtain ⟨A,hA,hg⟩ := h.growth
  obtain ⟨C,hC,hc⟩ := bound_reflection hν ht
  have hp : 0 < u/32 := by positivity
  refine ⟨C * (A * (u/32)^(-d)),?_⟩
  filter_upwards [scaled_support h.small hp,hg _ hp (by linarith)] with i hi hi'
  have hsep : 16 * ⌊u / 32 * n i⌋₊ ≤ ⌊u / 2 * n i⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith only [Nat.floor_le (show 0 ≤ u / 32 * (n i:ℝ) by positivity)]
  have h₀ := h.start i
  exact (hc _ (h₀.trans hi) (X i) (h.test i).scalar.bounded
    ((h.support i).mono (Finset.coe_subset.mpr (Cut.box_subset hi))) _ (by omega)).trans
      (mul_le_mul_of_nonneg_left hi' hC.le)

private theorem position (h : Packet ν d n r X) (hu : 0 < u) (hv : 0 < v)
    (hs : 3*v ≤ 4*u) :
    ∀ᶠ i in atTop, ⌊u/2 * n i⌋₊ + ⌊v * n i⌋₊ ≤ 2 * ⌊u * n i⌋₊ := by
  have hl : Tendsto (fun i => (n i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.strict.tendsto_atTop
  filter_upwards [hl.eventually_ge_atTop (12/u)] with i hi
  have hn := (div_le_iff₀' hu).mp hi
  have hh := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) (n i))
  have he : (⌊u/2 * n i⌋₊:ℝ) + ↑⌊v * n i⌋₊ ≤ 2 * ↑⌊u * n i⌋₊ := by
    linarith only [hn,hh,Nat.floor_le (show 0 ≤ u/2 * (n i:ℝ) by positivity),
      Nat.floor_le (show 0 ≤ v * (n i:ℝ) by positivity),Nat.lt_floor_add_one (u * (n i:ℝ))]
  exact_mod_cast he

private theorem step (h : Packet ν d n r X)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hu : 0 < u) (hu' : u ≤ 10) (hv : 0 < v) (hs : 3*v ≤ 4*u)
    (hz : Tendsto (fun i => reflection ν (X i) ⌊v * n i⌋₊) atTop (𝓝 0)) :
    Tendsto (fun i => reflection ν (X i) ⌊u * n i⌋₊) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := h.bounded hν ht hu hu'
  have hl := (hz.const_mul B).sqrt
  rw [mul_zero,Real.sqrt_zero] at hl
  refine squeeze_zero' (.of_forall fun _ => Real.sqrt_nonneg _) ?_ hl
  filter_upwards [hB,h.position hu hv hs,scaled_support h.small (half_pos hu),
    scaled_support h.small hv] with i hi hm ha hb
  exact (le_abs_self _).trans (Real.abs_le_sqrt
    ((midpoint hν (h.test i).scalar.bounded (h.support i) ha hb hm).trans
      (mul_le_mul_of_nonneg_right hi (Real.sqrt_nonneg _))))

theorem propagate (h : Packet ν d n r X)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hz : Tendsto (fun i => pairing ν (n i) (X i) (X i)) atTop (𝓝 0))
    (hu : 0 < u) (hu' : u ≤ 10) :
    Tendsto (fun i => reflection ν (X i) ⌊u * n i⌋₊) atTop (𝓝 0) := by
  have hy := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num)).const_mul 10
  rw [mul_zero] at hy
  obtain ⟨k,hk⟩ := (hy.eventually_le_const hu).exists
  induction k generalizing u with
  | zero =>
    rw [pow_zero,mul_one] at hk
    rw [le_antisymm hu' hk]
    have hh := hz.sqrt
    rw [Real.sqrt_zero] at hh
    refine hh.congr fun i => ?_
    rw [show (10:ℝ) * (n i:ℝ) = ↑(10 * n i : ℕ) by norm_num, Nat.floor_natCast]
    rfl
  | succ k ih =>
    let v := 10 * ((3:ℝ)/4)^k
    have hv : 0 < v := by unfold v; positivity
    have hv' : v ≤ 10 := mul_le_of_le_one_right (by norm_num)
      (pow_le_one₀ (by norm_num) (by norm_num))
    rw [pow_succ,← mul_assoc] at hk
    exact h.step hν ht hu hu' hv (by unfold v; linarith only [hk]) (ih hv hv' le_rfl)

theorem vanishes (h : Packet ν d n r X)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hz : Tendsto (fun i => pairing ν (n i) (X i) (X i)) atTop (𝓝 0)) :
    Tendsto (fun i => prediction (X i) (n i)) atTop (𝓝 0) := by
  obtain ⟨A,_,hg⟩ := h.growth
  exact detects hν ht h.strict.tendsto_atTop (fun i => (h.test i).scalar.bounded) h.support
    h.small (fun _ hu hu' => ⟨_,hg _ hu hu'.le⟩)
    (fun _ hu hu' => h.propagate hν ht hz hu (by linarith))

end Packet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror
end
