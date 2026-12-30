module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Zoom
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One step of scales for a table whose radial vector decays with a given
power. The price of all images at the next scale consists of the old price
with a better power and of a geometric mean with the vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Stress (magneticExtension)
open Stress.Insertion.Radial (UnitRadius flow)
open Equator.Rigid (normalizedKernel)
open Mobius Mobius.Table
open scoped Topology

/-- The radial vector of a table decays with the power `b` down to the
scale `t₀`. -/
def Falls (Q : FieldLaw 2) (Δ b t₀ N : ℝ) (Z : Table) : Prop :=
  ∀ t, t₀ ≤ t → UnitRadius t →
    ‖flow (magneticExtension (normalizedKernel Q)) Δ t (state (normalizedKernel Q) Δ Z)‖ ≤ t^b * N

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {b : ℝ}

theorem exists_step (hν : IsFreeBoundaryState betaChi ν) (hb : 0 ≤ b) : ∃ K : ℝ, 0 < K ∧
    ∀ {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}, IsRawField F → p ≠ 0 →
      Q ∈ clusterLaws ν F p → Letter.Packet.Field.Radial.System Q Δ →
      ∀ {Z : Table} {A B N t₀ : ℝ}, 4096 ≤ B → t₀ ≤ B⁻¹ → 0 ≤ A → 0 ≤ N → Z ∈ Clean (Inner 0 unit) →
        Moved hν F p Q Δ Z 0 unit A → Falls Q Δ b t₀ N Z →
          Moved hν F p Q Δ Z 0 (B*unit) (K * (A/B^(b+1) + Real.sqrt (N*A) / B^(b/2))) := by
  obtain ⟨C,hC,hc⟩ := crossing_bound hν
  obtain ⟨C₃,hC₃,h₃⟩ := transfer hν (b := b+1) (by linarith)
  obtain ⟨C₄,hC₄,h₄⟩ := widen hν
  let K₂ := 2^(b/2) * Real.sqrt C
  let K := C₃ * 512^(b+1) * (2^(b+1) * C₄ + K₂)
  have hK₂ : 0 < K₂ := by unfold K₂; positivity
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro F p Q Δ hS hp hQ s₀ Z A B N t₀ hB' ht₀ hA hN hZ₀ hmov hdec h h₀ hf
  have hBpos : 0 < B := by linarith only [hB']
  let w := h.weight 0
  have hw : 0 < w := Motion.weight_pos hf.center
  have hf₁ : Far h 0 unit 1024 := hf.relax unit_pos (by norm_num) (by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact le_mul_of_one_le_left unit_pos.le (by linarith only [hB']))
  have hf₂ : Far h 0 unit 64 := hf₁.relax unit_pos le_rfl (by linarith only [unit_pos])
  have hZ : Z ∈ Clean (Ball 0 unit) := clean_mono (inner_ball 0 unit) hZ₀
  let Y := act Δ h Z
  have hin₀ : Y ∈ Clean (ball 0 (2*(w*unit))) := act_inside h hZ hf₂ h₀
  have hsmall : 2*(w*unit) ≤ 2*w := by
    unfold unit
    linarith only [hw]
  have hin : Y ∈ Clean (ball 0 (2*w)) := clean_mono (ball_subset_ball hsmall) hin₀
  have hP : Priced hν F p Q Y (2*w) (C₄*A) := by
    refine h₄ hQ (mul_pos two_pos (mul_pos hw unit_pos)) ?_ hin₀ (hmov h h₀ hf₁)
    unfold unit
    linarith only [hw]
  have hR : 2*(2*w) < 2*(w*(B*unit)) := by
    unfold unit
    nlinarith only [mul_le_mul_of_nonneg_left hB' hw.le,hw]
  have hBp : 0 < B^(b/2+1) := Real.rpow_pos_of_pos hBpos _
  have hwp : 0 < w^(b+1) := Real.rpow_pos_of_pos hw _
  have hres := h₃ hS hp hQ (T := Y) (A := w^(b+1) * (K₂ * B^(b/2+1) * Real.sqrt (N*A)))
    (mul_pos two_pos hw) hR (by positivity) hin hP fun s hs => ?_
  · refine hres.mono ?_
    have he₁ : (2*w)^(b+1) = 2^(b+1) * w^(b+1) := Real.mul_rpow zero_le_two hw.le
    have he₂ : (2*(w*(B*unit)))^(b+1) = w^(b+1) * B^(b+1) / 512^(b+1) := by
      rw [← Real.mul_rpow hw.le hBpos.le,← Real.div_rpow (by positivity) (by norm_num)]
      congr 1
      unfold unit
      ring
    have he₃ : B^(b+1) = B^(b/2+1) * B^(b/2) := by
      rw [← Real.rpow_add hBpos]
      congr 1
      ring
    have h512 : (0:ℝ) < 512^(b+1) := by positivity
    have hB₂ : 0 < B^(b/2) := Real.rpow_pos_of_pos hBpos _
    have hx : 0 ≤ A/B^(b+1) := div_nonneg hA (Real.rpow_nonneg hBpos.le _)
    have hy : 0 ≤ Real.sqrt (N*A) / B^(b/2) := by positivity
    have he₄ : C₃ * ((2*w)^(b+1) * (C₄*A) + w^(b+1) * (K₂ * B^(b/2+1) * Real.sqrt (N*A))) /
        (2*(w*(B*unit)))^(b+1) = C₃ * 512^(b+1) * (2^(b+1) * C₄ * (A/B^(b+1)) +
          K₂ * (Real.sqrt (N*A) / B^(b/2))) := by
      rw [he₁,he₂,he₃]
      field_simp
    rw [he₄]
    unfold K
    rw [mul_assoc (C₃ * 512^(b+1))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h₁ : 0 ≤ K₂ * (A/B^(b+1)) := mul_nonneg hK₂.le hx
    have h₂ : 0 ≤ 2^(b+1) * C₄ * (Real.sqrt (N*A) / B^(b/2)) := by positivity
    linarith only [h₁,h₂]
  · let S := s/w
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
    have ht : UnitRadius (2/S) := ⟨by positivity,(div_le_one hSpos).mpr (by linarith only [hSlow])⟩
    have htlow : t₀ ≤ 2/S := by
      refine ht₀.trans ?_
      rw [inv_eq_one_div]
      exact div_le_div₀ zero_le_two one_le_two hSpos hSB
    have hZ' : Z ∈ Clean (Inner 0 1) := clean_mono (inner_mono (by unfold unit; norm_num)) hZ₀
    have h₅ := hc hS hp hQ s₀.geometry.conformal d hZ₀ hmov
    rw [sphere_state s₀.geometry.conformal s₀.geometry.bounded (half_pos hSpos)
      (by linarith only [hSlow]) hZ',inv_div] at h₅
    have h₆ : value (normalizedKernel Q) (Y * reflect s Y) ≤ (2/S)^b * N * (C*A) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [← hsS]
      refine h₅.trans ?_
      rw [mul_pow ((2/S)^b * N)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hdec _ htlow ht) 2) (sq_nonneg _)
    have h₇ : Real.sqrt (value (normalizedKernel Q) (Y * reflect s Y)) ≤
        (2/S)^(b/2) * (Real.sqrt C * Real.sqrt (N*A)) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,h₆.trans (le_of_eq ?_)⟩
      rw [mul_pow,mul_pow,Real.sq_sqrt hC.le,Real.sq_sqrt (mul_nonneg hN hA),← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      push_cast
      rw [div_mul_cancel₀ b two_ne_zero]
      ring
    have h₈ : S^(b+1) * (2/S)^(b/2) = 2^(b/2) * S^(b/2+1) := by
      rw [Real.div_rpow zero_le_two hSpos.le,show b+1 = (b/2+1) + b/2 by ring,Real.rpow_add hSpos]
      field_simp
    have h₉ : S^(b/2+1) ≤ B^(b/2+1) := Real.rpow_le_rpow hSpos.le hSB (by linarith)
    calc
      _ ≤ s^(b+1) * ((2/S)^(b/2) * (Real.sqrt C * Real.sqrt (N*A))) :=
        mul_le_mul_of_nonneg_left h₇ (Real.rpow_nonneg (by rw [← hsS]; positivity) _)
      _ = w^(b+1) * (S^(b+1) * (2/S)^(b/2)) * (Real.sqrt C * Real.sqrt (N*A)) := by
        rw [← hsS,Real.mul_rpow hw.le hSpos.le]
        ring
      _ = w^(b+1) * (K₂ * S^(b/2+1) * Real.sqrt (N*A)) := by
        rw [h₈]
        unfold K₂
        ring
      _ ≤ _ := by gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
