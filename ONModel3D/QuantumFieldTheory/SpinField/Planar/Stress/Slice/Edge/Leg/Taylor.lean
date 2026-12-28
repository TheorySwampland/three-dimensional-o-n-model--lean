module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Read

/-!
# Absolute control for varying test coefficients

The smooth tensor and spin tests may be replaced by any finite array
of measurable coefficients subject to the same support and size bounds.
In particular all coefficients may be first differences of the tests.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
variable {n : ℕ} {B d : ℝ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

namespace Slice.Leg

variable {L : Set (Config 2 (n+1))} {U r : ℝ}

/-- The pointwise hypotheses on an array of test coefficients. -/
def Supported (L : Set (Config 2 (n+1))) (r U : ℝ) (w : Coeff n) : Prop :=
  ∀ l b, AEStronglyMeasurable (w l b) volume ∧ ∀ Y, w l b Y ≠ 0 →
    Y ∈ L ∧ |w l b Y| ≤ U ∧ NearLeg r Y

theorem Supported.mul {w : Coeff n} (hw : Supported L r U w) {m : Config 2 (n+1) → ℝ}
    (hm : AEStronglyMeasurable m volume) {V : ℝ} (hb : ∀ Y, |m Y| * U ≤ V) :
    Supported L r V (fun l b => m * w l b) := by
  intro l b
  refine ⟨hm.mul (hw l b).1, fun Y hne => ?_⟩
  obtain ⟨hL, hU, hn⟩ := (hw l b).2 Y (ne_zero_and_ne_zero_of_mul hne).2
  refine ⟨hL,?_,hn⟩
  simp only [Pi.mul_apply, abs_mul]
  exact (mul_le_mul_of_nonneg_left hU (abs_nonneg _)).trans (hb Y)

theorem measurable_term (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (t : Spacing) {w : Coeff n}
    (hw : Supported L r U w) (l b j s i) :
    AEStronglyMeasurable (term K t w l b j s i) volume := by
  let F := fun (R : ℕ+) (Y : Config 2 (n+1)) =>
    magneticPair ν z t R l j s i (indices (ratioMesh t R) Y)
  have hm (R) : Measurable (F R) :=
    (measurable_of_countable (magneticPair ν z t R l j s i)).comp (measurable_indices _)
  exact (hw l b).1.mul (aestronglyMeasurable_of_tendsto_ae atTop
    (fun R => (hm R).aestronglyMeasurable) (magneticPair_tendsto hν hS h t l j s i))

theorem signed_reading (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (hL : IsCompact L) (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : Spacing, t.val ≤ 1 → ∀ u : ℝ, t.val ≤ u →
      ∀ w : Coeff n, Supported L (d*u) 1 w →
        Integrable (reading K Δ B t w) ∧
          |∫ Y, reading K Δ B t w Y| ≤ C * (u / t.val)^3 := by
  have hp : 0 < 2*Δ := by linarith [h.lower]
  have hp' : 2*Δ < 3 := by linarith [h.upper]
  obtain ⟨C,_,hc⟩ := masked_cost hp hp' hL hd (count_pos (n+2) zero_le_one).le
  obtain ⟨D,hD,hs⟩ := cubic_sum Δ B C hp' n
  refine ⟨D,hD,?_⟩
  intro t ht u hu w hw
  have hterm (l b j s i) : Integrable (term K t w l b j s i) ∧
      |t.val ^ (2*Δ) * ∫ Y, term K t w l b j s i Y| ≤ C * u ^ 3 := by
    apply hc t ht u hu j s _ (measurable_term hν hS h t hw l b j s i)
    let v := (Real.sqrt 2 * t.val) • faceDirection j s
    have hv : v ≠ 0 := smul_ne_zero (mul_ne_zero (by positivity) t.property.ne')
      (faceDirection_ne_zero j s)
    filter_upwards [kernel_bound hν hS h v hv (Fin.cons i (Fin.cons i l))] with Y hY hne
    obtain ⟨hZ, hw', k, hk⟩ := (hw l b).2 Y (ne_zero_and_ne_zero_of_mul hne).1
    have hr : d*u ≤ (d+2)*u := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by norm_num)) (t.property.trans_le hu).le
    refine ⟨⟨k,hZ,hk.trans hr⟩,?_⟩
    unfold term
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw').trans hY
  obtain ⟨hi,he⟩ := integral_reading Δ B t w (fun l b j s i => (hterm l b j s i).1)
  have hr : t.val ^ (2*Δ - 3 - 2*Δ) * u^3 = (u / t.val)^3 := by
    rw [show 2*Δ - 3 - 2*Δ = -(3:ℝ) by ring, Real.rpow_neg t.property.le,
      show t.val ^ (3:ℝ) = t.val ^ (3:ℕ) by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast t.val 3,
      div_pow, div_eq_mul_inv, mul_comm]
  refine ⟨hi,?_⟩
  rw [he, ← hr]
  apply hs t u (t.property.trans_le hu).le
  exact fun l b j s i => (hterm l b j s i).2


/-- The bound scales linearly in the common coefficient bound. -/
theorem absolute_reading (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (hL : IsCompact L) (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : Spacing, t.val ≤ 1 → ∀ u : ℝ, t.val ≤ u →
      ∀ U : ℝ, 0 < U → ∀ w : Coeff n, Supported L (d*u) U w →
        Integrable (reading K Δ B t w) ∧
          (∫ Y, |reading K Δ B t w Y|) ≤ U * (C * (u / t.val)^3) := by
  obtain ⟨C,hC,hc⟩ := signed_reading hν hS h B hL hd
  refine ⟨C,hC,?_⟩
  intro t ht u hu U hU w hw
  let g : Coeff n := fun l b => (fun _ => U⁻¹) * w l b
  have hg : Supported L (d*u) 1 g := hw.mul aestronglyMeasurable_const
    (fun _ => by rw [abs_of_pos (inv_pos.mpr hU), inv_mul_cancel₀ hU.ne'])
  have hi := (hc t ht u hu g hg).1
  obtain ⟨m,hm,hb,_,he⟩ := absolute_cut (m := fun _ => 1) aestronglyMeasurable_const hi
    (fun _ => by simp)
  have hn := (hc t ht u hu _ (hg.mul hm (V := 1)
    (fun Y => (mul_one _).trans_le (hb Y)))).2
  have hl : (∫ Y, |reading K Δ B t g Y|) ≤ C * (u / t.val)^3 := by
    refine le_trans ?_ ((le_abs_self _).trans hn)
    apply le_of_eq
    refine integral_congr_ae (ae_of_all _ fun Y => ?_)
    dsimp only
    rw [reading_mul K Δ B t g m Y]
    simpa only [one_mul] using (he Y).symm
  have hscale : reading K Δ B t w = fun Y => U * reading K Δ B t g Y := by
    ext Y
    unfold g
    rw [reading_mul, mul_inv_cancel_left₀ hU.ne']
  rw [hscale]
  refine ⟨hi.const_mul U, ?_⟩
  simp only [abs_mul, abs_of_pos hU, integral_const_mul]
  exact mul_le_mul_of_nonneg_left hl hU.le

end Slice.Leg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
