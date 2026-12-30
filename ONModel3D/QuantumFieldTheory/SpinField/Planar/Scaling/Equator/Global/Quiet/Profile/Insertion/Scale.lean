module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Deposit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Grid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Express the physical cost of a bounded source on a ball of
radius v in the block unit at that radius. The factor v cubed
pays for the cells, with at most a three-quarter power loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open NonGaussian MeasureTheory Real Set Stress.Fixed.Gap

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {v t : ℝ}

def expense (v : ℝ) := v^(9/4:ℝ)

theorem expense_mem (h : v ∈ Ioc (0:ℝ) 1) : expense v ∈ Ioc (0:ℝ) 1 :=
  ⟨rpow_pos_of_pos h.1 _,rpow_le_one h.1.le h.2 (by norm_num)⟩

theorem width_scale (t : ℝ) (hv : 0 < v) :
    Profile.width (log v+t) = ⌈v*exp t⌉₊ := by
  rw [Profile.width,exp_add,exp_log hv]

theorem unit_cost (hν : IsFreeBoundaryState betaChi ν) :
    ∃ K > (0:ℝ), ∀ t, ∀ v ∈ Ioc (0:ℝ) 1, 1 ≤ v*exp t →
      ((exp t)^3)⁻¹ / amp ν t * Report.unit ν ⌈v*exp t⌉₊ ≤ K * expense v := by
  obtain ⟨L,hL,hl⟩ := grid hν
  obtain ⟨C,hC,hc⟩ := amp_ratio hν
  have hL' := zero_lt_one.trans_le hL
  have hC' := zero_lt_one.trans_le hC
  refine ⟨8*L*C,by positivity,fun t v hv h₁ => ?_⟩
  let q := log v + t
  let n := ⌈v * exp t⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (zero_lt_one.trans_le h₁)
  have hnr : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hv' := hv.1
  have hq := amp_pos ν q
  have ht := amp_pos ν t
  have hl' := (hl q).2.2
  rw [show Profile.width q = n from width_scale t hv'] at hl'
  have ha : amp ν q / amp ν t ≤ C * v^(-(3/4:ℝ)) := by
    have h := (hc q (-log v) (neg_nonneg.mpr (log_nonpos hv'.le hv.2))).2
    rw [show q + -log v = t by unfold q; ring] at h
    rwa [rpow_def_of_pos hv',show log v * (-(3/4:ℝ)) = 3/4 * -log v by ring]
  have hw : (n:ℝ)/exp t ≤ 2*v := by
    rw [div_le_iff₀ (exp_pos _)]
    unfold n
    linarith only [h₁,Nat.ceil_lt_add_one (zero_le_one.trans h₁)]
  have hvp : v^(-(3/4:ℝ)) * v^3 = expense v := by
    rw [← Real.rpow_natCast,← rpow_add hv',expense]
    norm_num
  calc
    _ = (Report.unit ν n / (n:ℝ)^3 * (amp ν q)⁻¹) * (amp ν q / amp ν t) *
        ((n:ℝ)/exp t)^3 := by
      change ((exp t)^3)⁻¹ / amp ν t * Report.unit ν n = _
      field_simp
    _ ≤ L * (C * v^(-(3/4:ℝ))) * (2*v)^3 :=
      mul_le_mul (mul_le_mul hl' ha (by positivity) hL'.le)
        (pow_le_pow_left₀ (by positivity) hw 3) (by positivity) (by positivity)
    _ = _ := by rw [← hvp]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
end
