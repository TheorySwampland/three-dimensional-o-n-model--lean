module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Bias
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! All smooth upper-edge tests follow from polynomial variations at
the midpoint. A nonzero variation can be rescaled by any real number.
When all variations vanish, the posterior is constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open MeasureTheory Filter Set
open scoped Polynomial Topology Real ContDiff

variable {d : ℝ → ℝ → ℝ} {P F : ℝ → ℝ} {s D A : ℝ}

theorem Band.constant (h : Band P) (hz : ∀ q, gain P s q (1 / 2) = 0) (x : ℝ) :
    P x = P s := by
  have hc := h.signal_continuous s
  have he : EqOn (signal P s (1 / 2)) (fun _ => 0) (Ioo (1 / 2) 1) := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ isOpen_Ioo hc continuousOn_const
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hc.locallyIntegrableOn measurableSet_Ioo)
    intro g hg _ ht
    have hs : tsupport g ⊆ Ioo (0 : ℝ) 1 :=
      ht.trans (Ioo_subset_Ioo_left (by norm_num))
    have hh := h.test_zero s (1 / 2) hz hg.continuous
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hr (hs h)), zero_mul])] at hh
    exact hh
  obtain ⟨r, hr, hv⟩ := top_surjective (x - s)
  have h₀ : signal P s (1 / 2) r = 0 := he hr
  rw [signal, hv, add_sub_cancel] at h₀
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left
    (height_pos ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hr.1, hr.2⟩).ne')).symm

theorem coefficient_scale (h : A ∈ coefficients d D) (r : ℝ) : r * A ∈ coefficients d D := by
  obtain ⟨C, hC, hl⟩ := h
  refine ⟨r ^ 2 * C, by positivity, fun u z hz => hl (u * r) z ?_⟩
  exact hz.trans_eq (by ring)

theorem trial_of_polynomial (h : Band P)
    (ha : ∀ q, gain P s q (1 / 2) ∈ coefficients d D) :
    Trial d D P s := by
  intro g _ _ _
  apply subset_closure
  by_cases he : ∀ q, gain P s q (1 / 2) = 0
  · have hv : variation P s = 0 := by
      funext t
      rw [variation, h.constant he (s + frequency t), sub_self, zero_div, Pi.zero_apply]
    simpa only [hv, Pi.zero_apply, mul_zero, integral_zero, he] using ha 0
  push Not at he
  obtain ⟨q, hq⟩ := he
  let L := ∫ t, g t * variation P s t
  have h' := coefficient_scale (ha q) (L / gain P s q (1 / 2))
  rwa [div_mul_cancel₀ _ hq] at h'

/-- The fixed-angle lower test after optimizing the scalar modulus.
The energy price is arbitrary but finite for each polynomial. -/
def Tests (d : ℝ → ℝ → ℝ) (F P : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ q : ℝ[X], ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ Ioo (0 : ℝ) 1, ∀ u : ℝ,
    Below d c ((2 * u * gain P s q c - u ^ 2 * C - bias F s c) / (2 * π))

theorem Tests.trial (ht : Tests d F P s) (h : Band P) (hf : Density F)
    (hu : UpperTest d) (hb : Floor d) :
    Trial d (drift law F s) P s := by
  apply trial_of_polynomial h
  intro q
  obtain ⟨C, hC, hl⟩ := ht q
  rw [← bias_integral hf]
  have hp : (1 : ℝ) / 2 ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  exact local_coefficient hu hb (bias_integrable hf s)
    (fun c hc => by simpa using hl c hc 0) hp (h.continuous_gain s q).continuousAt hC
    ((isOpen_Ioo.eventually_mem hp).mono hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
