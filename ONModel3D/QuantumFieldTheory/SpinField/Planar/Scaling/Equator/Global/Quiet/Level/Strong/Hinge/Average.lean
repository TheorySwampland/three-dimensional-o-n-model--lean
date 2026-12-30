module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Average.Weight
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-! A moving endpoint is priced by an increment of a bounded
monotone function. Use a measurable majorant throughout, so that
neither the choice of frames nor the pointwise suprema over them
have to be measurable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge

open Real Set Filter MeasureTheory

def zone := Icc (-11:ℝ) 11

def Average (P : ℝ → ℝ → Prop) (C : ℝ) : Prop :=
  ∃ β : ℝ → ℝ, Measurable β ∧ Integrable β ∧ (∀ u, 0 ≤ β u) ∧
    (∫ u, β u) ≤ C ∧ ∀ᵐ u : ℝ, u ∈ zone → P u (β u)

variable {P Q : ℝ → ℝ → Prop} {C D s : ℝ} {J : ℝ → ℝ}

theorem Average.mono (h : Average P C) (hc : C ≤ D) : Average P D := by
  obtain ⟨β,hm,hi,hn,hb,ha⟩ := h
  exact ⟨β,hm,hi,hn,hb.trans hc,ha⟩

theorem Average.constant (hc : 0 ≤ C) (hp : ∀ u ∈ zone, P u C) : Average P (22*C) := by
  refine ⟨zone.indicator fun _ => C,measurable_const.indicator measurableSet_Icc,
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc,
    by intro u; by_cases hu : u ∈ zone <;> simp [hu,hc],?_,Eventually.of_forall fun u hu => ?_⟩
  · rw [zone,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-11:ℝ) ≤ 11),
      intervalIntegral.integral_const,smul_eq_mul]
    norm_num
  rw [indicator_of_mem hu]
  exact hp u hu

theorem zone_neg {r : ℝ} (h : r ∈ zone) : -r ∈ zone := by
  constructor <;> linarith only [h.1,h.2]

theorem Average.reverse (h : Average P C) : Average (fun u b => P (-u) b) C := by
  obtain ⟨β,hm,hi,hn,hb,ha⟩ := h
  have hr := Measure.measurePreserving_neg (volume : Measure ℝ)
  refine ⟨fun u => β (-u),hm.comp measurable_neg,hr.integrable_comp_of_integrable hi,
    fun u => hn (-u),?_,?_⟩
  · rw [integral_neg_eq_self β volume]
    exact hb
  exact (hr.quasiMeasurePreserving.ae ha).mono fun _ hu hz => hu (zone_neg hz)

private theorem interval_cost (hm : Monotone J) (hh : ∀ u, 0 ≤ J u)
    (hc : ∀ u, J u ≤ C) (hs : 0 ≤ s) :
    (∫ u in zone, J (u+s)-J u) ≤ s*C := by
  have hi (a b : ℝ) : IntervalIntegrable J volume a b := hm.intervalIntegrable
  rw [zone,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-11:ℝ) ≤ 11),
    intervalIntegral.integral_sub (Corner.Average.mono_shift hm s).intervalIntegrable (hi _ _),
    intervalIntegral.integral_comp_add_right]
  have ht := intervalIntegral.integral_add_adjacent_intervals (hi (-11) (-11+s)) (hi _ (11+s))
  have hu := intervalIntegral.integral_add_adjacent_intervals (hi (-11) 11) (hi _ (11+s))
  have hl : 0 ≤ ∫ u in (-11:ℝ)..(-11+s), J u :=
    intervalIntegral.integral_nonneg_of_forall (le_add_of_nonneg_right hs) hh
  have hb : (∫ u in (11:ℝ)..(11+s), J u) ≤ ∫ _ in (11:ℝ)..(11+s), C :=
    intervalIntegral.integral_mono_on (le_add_of_nonneg_right hs) (hi _ _)
      intervalIntegrable_const (fun u _ => hc u)
  rw [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul] at hb
  linarith only [ht,hu,hl,hb]

theorem Average.step (hm : Monotone J) (hh : ∀ u, 0 ≤ J u)
    (hc : ∀ u, J u ≤ C) (hs : 0 ≤ s) (h : Average Q D)
    (hp : ∀ᵐ u : ℝ, u ∈ zone → ∀ d : ℝ, Q (-u) d → P u (J (u+s)-J u+2*d)) :
    Average P (s*C + 2*D) := by
  let f (u : ℝ) := J (u+s)-J u
  have ht := Corner.Average.mono_shift hm s
  have hf : IntegrableOn f zone :=
    ((ht.monotoneOn _).integrableOn_isCompact isCompact_Icc).sub
      ((hm.monotoneOn _).integrableOn_isCompact isCompact_Icc)
  have hi := hf.integrable_indicator measurableSet_Icc
  have hu : Measurable (zone.indicator f) :=
    (ht.measurable.sub hm.measurable).indicator measurableSet_Icc
  obtain ⟨β,hβ,hβ',hn,hb,ha⟩ := h.reverse
  refine ⟨fun u => zone.indicator f u + 2*β u,hu.add (measurable_const.mul hβ),
    hi.add (hβ'.const_mul 2),?_,?_,?_⟩
  · intro u
    have hv : 0 ≤ f u := sub_nonneg.mpr (hm (le_add_of_nonneg_right hs))
    apply add_nonneg _ (mul_nonneg (by norm_num) (hn u))
    by_cases hz : u ∈ zone <;> simp [hz,hv]
  · rw [integral_add hi (hβ'.const_mul 2),integral_indicator (show MeasurableSet zone from measurableSet_Icc),
      integral_const_mul]
    exact add_le_add (interval_cost hm hh hc hs) (mul_le_mul_of_nonneg_left hb (by norm_num))
  filter_upwards [hp,ha] with u hp' ha' hz
  rw [indicator_of_mem hz]
  exact hp' hz _ (ha' hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge
end
