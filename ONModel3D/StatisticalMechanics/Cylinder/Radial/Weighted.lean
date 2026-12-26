module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Build
public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Cascade
import Mathlib.Tactic

/-! The projected scalar flux is bounded by the Dirichlet energy at variance scale volume times width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory Finset
open scoped InnerProductSpace

open Cylinder.Periodic (T)
open FixedCenter.Large (prismMap)

namespace Weight

variable {Ω X : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
  [CompactSpace Ω] [AddCommGroup X] [Fintype X] {μ : Measure Ω} [IsFiniteMeasure μ]
  {p : Site →+ X} {h C J : ℝ}

theorem local_le (F : Frame μ p h C J) {w m f : Ω → X → ℝ}
    (hw : Continuous w) (hb : Continuous fun σ i => m σ i * f σ i)
    (hi : ∀ i, Integrable (fun σ => f σ i ^ 4) μ)
    (hf : ∀ i, (∫ σ, f σ i ^ 4 ∂μ) ≤ C)
    (hX : ∀ᵐ σ ∂μ, ∑ i, (m σ i * (w σ i - F.U σ i)) ^ 2 / F.D σ i ≤ F.G σ) :
    |(∫ σ, ∑ i, m σ i * f σ i * w σ i ∂μ) - F.pair (fun σ i => m σ i * f σ i) 0| ≤
      rate X C J := by
  have hc : Continuous (fun σ => ∑ i, m σ i * f σ i * w σ i) :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hb).mul ((continuous_apply i).comp hw)
  have he : (∫ σ, ∑ i, m σ i * f σ i * w σ i ∂μ) - F.pair (fun σ i => m σ i * f σ i) 0 =
      ∫ σ, ∑ i, f σ i * (m σ i * (w σ i - F.U σ i)) ∂μ := by
    rw [Frame.pair, ← integral_sub (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      (F.pair_integrable hb _)]
    apply integral_congr_ae
    filter_upwards with σ
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [add_zero]; ring
  rw [he]
  have h := bound (f := f) (X := fun σ i => m σ i * (w σ i - F.U σ i))
    F.pos.le one_pos F.nonneg F.positive F.square F.moment hi
    (fun i => by simpa using hf i) F.finite F.total hX
  simpa only [Real.sqrt_one, div_one] using h

omit [OpensMeasurableSpace Ω] [CompactSpace Ω] [IsFiniteMeasure μ] in
theorem source_of {B : ℝ} {L : ℕ} {m f : Ω → X → ℝ}
    (hb : Continuous fun σ i => m σ i * f σ i)
    (hB : Blocks μ p L m f B) (hBC : B ≤ C) :
    Source μ p L (fun σ i => m σ i * f σ i) C :=
  ⟨hb, fun k hk hL i => (hB.2.1 k hk hL i).trans
    (mul_le_mul_of_nonneg_right hBC (by positivity)),
    hB.2.2.trans (mul_le_mul_of_nonneg_right hBC (by positivity))⟩

end Weight

open Weight

def factor (r : ℕ) (C : ℝ) := ((6 * (r : ℝ) + 9) * C)^2

variable {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
  [CompactSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {r : ℕ} [NeZero r] {L : ℕ+} {h β K B : ℝ}
  {m f : Ω → T (r * L.val) L → ℝ}
  {M : Ω → T (r * L.val) L → T (r * L.val) L → ℝ}

theorem weighted
    (hR : Resistance μ β h (prismMap (r * L.val) L.val) m M K) (hK : 0 < K)
    (hB : Blocks μ (prismMap (r * L.val) L.val) L.val m f B)
    (hh : 1 ≤ h * Fintype.card (T (r * L.val) L)) (hm : Continuous m)
    (hM : Continuous M) (hf : Continuous f)
    (w : Ω → T (r * L.val) L → ℝ) (hw : Continuous w) :
    (∫ σ, ∑ i, m σ i * f σ i * w σ i ∂μ)^2 ≤
      factor r (max K B) * Fintype.card (T (r*L.val) L) * L.val *
      ∫ σ, energy β h (prismMap (r*L.val) L.val) (m σ) (M σ) (w σ) ∂μ := by
  let p := prismMap (r*L.val) L.val
  let C := max K B
  let J := ∫ σ, energy β h p (m σ) (M σ) (w σ) ∂μ
  let b := fun σ i => m σ i * f σ i
  let R := rate (T (r*L.val) L) C J

  have he : Continuous (fun σ => energy β h p (m σ) (M σ) (w σ)) := by
    unfold energy
    fun_prop
  obtain ⟨F,hF⟩ := realize hR hK (le_max_left K B) hh hw
    (he.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hc : Continuous b := hm.mul hf
  have hJ : 0 ≤ J := F.nonneg
  have hlocal := local_le F hw hc
    (fun i => (((continuous_apply i).comp hf).pow 4).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (fun i => (hB.1 i).trans (le_max_right K B)) hF
  let q := ∫ σ, ∑ i, m σ i * f σ i * w σ i ∂μ
  have h1 : |q| ≤ R + share r L.val 1 * R := by
    have hq := abs_add_le (q - F.pair b 0) (F.pair b 0)
    rw [sub_add_cancel] at hq
    exact hq.trans (add_le_add hlocal (full F (source_of hc hB (le_max_right K B))))
  have hR' : 0 ≤ R := rate_nonneg _ F.pos.le _
  have h2 : |q| ≤ ((6 * (r:ℝ) + 9) * √L.val) * R := by
    apply h1.trans
    rw [share, Real.sqrt_one]
    linarith only [hR']
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs] at h3
  refine h3.trans_eq ?_
  simp only [R, rate, factor, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hJ]
  unfold C J p
  ring


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
end
