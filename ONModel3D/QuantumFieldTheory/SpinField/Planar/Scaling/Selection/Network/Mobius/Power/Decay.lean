module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! From reflected norms to prices at the next scale. Only the values of the
correlations enter, so a field may sit at the center of the table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Stress (magneticExtension)
open Stress.Insertion.Radial (UnitRadius flow)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Eliminate (Label pointVector realize low step)
open scoped Ring InnerProductSpace Topology

namespace Table.Power

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- A decay of the reflected norms of all images gives a small price of all
images at the next scale. -/
theorem contraction_values (m : ℕ) (hν : IsFreeBoundaryState betaChi ν) {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ} (hS : IsRawField F) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν F p) {A₀ K₁ : ℝ} (hK₁ : 0 ≤ K₁) :
    ∀ᶠ B : ℕ in atTop, ∀ {Z : Table} {M δ : ℝ}, 0 ≤ M → 0 ≤ δ → (B:ℝ)^((m+2)*2) * δ ≤ 1 →
      Z ∈ Clean (Ball 0 unit) → Moved hν F p Q Δ Z 0 unit (A₀*M) →
      (∀ h S, Crossing h 0 unit S → value (normalizedKernel Q)
        (act Δ h Z * reflect (h.weight 0 * S) (act Δ h Z)) ≤ (δ + (2/S)^((m+2)*2)) * (K₁*M^2)) →
      Moved hν F p Q Δ Z 0 (B*unit) (((B:ℝ)⁻¹)^m * M) := by
  obtain ⟨C₃,hC₃,h₃⟩ := transfer hν (b := ((m+2:ℕ):ℝ)) (by positivity)
  obtain ⟨C₄,hC₄,h₄⟩ := widen hν
  let K₂ := (1 + 2^(m+2)) * Real.sqrt K₁
  let K₃ := C₃ * 512^(m+2) * (2^(m+2) * (C₄ * A₀) + K₂)
  have hK₂ : 0 ≤ K₂ := by unfold K₂; positivity
  have hsq : Tendsto (fun B : ℕ => (B:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4096,hsq.eventually_ge_atTop K₃] with B hB hBK
  intro Z M δ hM hδ hδB hZ hmov hdec h h₀ hf
  have hB' : (4096:ℝ) ≤ B := by exact_mod_cast hB
  have hBpos : (0:ℝ) < B := by linarith only [hB']
  let w := h.weight 0
  have hw : 0 < w := Motion.weight_pos hf.center
  have hf₁ : Far h 0 unit 1024 := hf.relax unit_pos (by norm_num) (by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact le_mul_of_one_le_left unit_pos.le (by linarith only [hB']))
  have hf₂ : Far h 0 unit 64 := hf₁.relax unit_pos le_rfl (by
    linarith only [unit_pos])
  let Y := act Δ h Z
  have hin₀ : Y ∈ Clean (ball 0 (2*(w*unit))) :=
    act_inside h hZ hf₂ h₀
  have hsmall : 2*(w*unit) ≤ 2*w := by
    unfold unit
    linarith only [hw]
  have hin : Y ∈ Clean (ball 0 (2*w)) := clean_mono (ball_subset_ball hsmall) hin₀
  have hP : Priced hν F p Q Y (2*w) (C₄*(A₀*M)) := by
    refine h₄ hQ (mul_pos two_pos (mul_pos hw unit_pos)) ?_ hin₀ (hmov h h₀ hf₁)
    unfold unit
    linarith only [hw]
  have hR : 2*(2*w) < 2*(w*(B*unit)) := by
    unfold unit
    nlinarith only [mul_le_mul_of_nonneg_left hB' hw.le,hw]
  have hres := h₃ hS hp hQ (T := Y) (A := w^(m+2) * K₂ * M) (mul_pos two_pos hw) hR (by positivity)
    hin hP fun s hs => ?_
  · refine hres.mono ?_
    simp only [Real.rpow_natCast]
    have hden : 0 < (2*(w*(B*unit)))^(m+2) := by have := unit_pos; positivity
    rw [div_le_iff₀ hden]
    have he₁ : C₃ * ((2*w)^(m+2) * (C₄*(A₀*M)) + w^(m+2) * K₂ * M) =
        C₃ * (2^(m+2)*(C₄*A₀) + K₂) * (w^(m+2) * M) := by rw [mul_pow]; ring
    have he₂ : ((B:ℝ)⁻¹)^m * M * (2*(w*(B*unit)))^(m+2) = (B:ℝ)^2 * (1/512)^(m+2) * (w^(m+2)*M) := by
      unfold unit
      rw [show 2*(w*(B*(1/1024))) = (B:ℝ)*(1/512)*w by ring,
        mul_pow,mul_pow,pow_add (B:ℝ)]
      have hcancel : ((B:ℝ)⁻¹)^m * (B:ℝ)^m = 1 := by
        rw [← mul_pow,inv_mul_cancel₀ hBpos.ne',one_pow]
      calc
        _ = (((B:ℝ)⁻¹)^m * (B:ℝ)^m) * ((B:ℝ)^2 * (1/512)^(m+2) * (w^(m+2)*M)) := by ring
        _ = _ := by rw [hcancel,one_mul]
    rw [he₁,he₂]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have he₃ : C₃ * (2^(m+2)*(C₄*A₀) + K₂) = K₃ * (1/512)^(m+2) := by
      have hc : (512:ℝ)^(m+2) * (1/512)^(m+2) = 1 := by
        rw [← mul_pow]; norm_num
      unfold K₃
      calc
        _ = C₃ * (2^(m+2)*(C₄*A₀) + K₂) * ((512:ℝ)^(m+2) * (1/512)^(m+2)) := by rw [hc,mul_one]
        _ = _ := by ring
    rw [he₃]
    exact mul_le_mul_of_nonneg_right hBK (by positivity)
  · simp only [Real.rpow_natCast]
    let S := s/w
    have hsS : w*S = s := mul_div_cancel₀ s hw.ne'
    have hSlow : 4 ≤ S := by
      refine (le_div_iff₀ hw).mpr ?_
      linarith only [hs.1]
    have hShigh : S ≤ 2*(B*unit) := by
      refine (div_le_iff₀ hw).mpr ?_
      linarith only [hs.2]
    have hSpos : 0 < S := by linarith only [hSlow]
    have hSB : S ≤ B := by
      unfold unit at hShigh
      linarith only [hShigh,hBpos]
    have d : Crossing h 0 unit S := by
      refine ⟨h₀,unit_pos,?_,?_⟩
      · unfold unit
        linarith only [hSlow]
      · have hfar := hf.far
        linarith only [hfar,hShigh,mul_pos hBpos unit_pos]
    have hval := hdec h S d
    change value (normalizedKernel Q) (Y * reflect (w*S) Y) ≤ _ at hval
    rw [hsS] at hval
    have ht : 0 ≤ 2/S := by positivity
    have hbound : Real.sqrt (value (normalizedKernel Q) (Y * reflect s Y)) ≤
        (Real.sqrt δ + (2/S)^(m+2)) * (Real.sqrt K₁ * M) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,hval.trans ?_⟩
      have hs₁ := Real.sq_sqrt hδ
      have hs₂ := Real.sq_sqrt hK₁
      have h₅ : δ + (2/S)^((m+2)*2) ≤ (Real.sqrt δ + (2/S)^(m+2))^2 := by
        have h₆ : 0 ≤ Real.sqrt δ * (2/S)^(m+2) := by positivity
        calc
          _ = Real.sqrt δ^2 + ((2/S)^(m+2))^2 := by rw [hs₁,← pow_mul]
          _ ≤ _ := by linarith only [h₆,add_sq (Real.sqrt δ) ((2/S)^(m+2))]
      calc
        _ ≤ (Real.sqrt δ + (2/S)^(m+2))^2 * (K₁*M^2) :=
          mul_le_mul_of_nonneg_right h₅ (by positivity)
        _ = _ := by rw [mul_pow,mul_pow,hs₂]
    have h₆ : S^(m+2) * Real.sqrt δ ≤ 1 := by
      refine le_of_sq_le_sq ?_ zero_le_one
      rw [mul_pow,Real.sq_sqrt hδ,← pow_mul,one_pow]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hSpos.le hSB ((m+2)*2)) hδ).trans hδB
    have h₇ : S^(m+2) * (2/S)^(m+2) = 2^(m+2) := by
      rw [← mul_pow,mul_div_cancel₀ _ hSpos.ne']
    calc
      _ ≤ s^(m+2) * ((Real.sqrt δ + (2/S)^(m+2)) * (Real.sqrt K₁ * M)) :=
        mul_le_mul_of_nonneg_left hbound (by rw [← hsS]; positivity)
      _ = w^(m+2) * ((S^(m+2) * Real.sqrt δ + S^(m+2) * (2/S)^(m+2)) * (Real.sqrt K₁ * M)) := by
        rw [← hsS,mul_pow]
        ring
      _ ≤ w^(m+2) * ((1 + 2^(m+2)) * (Real.sqrt K₁ * M)) := by
        rw [h₇]
        gcongr
      _ = _ := by unfold K₂; ring

end Table.Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
