module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip.Constants
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Data.Int.Interval

/-! # A measurable periodic choice of angle charts -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Harmonic

open Set MeasureTheory

namespace Selection

def turns (x : ℝ) : ℤ := ⌊x/period⌋
def phase (x : ℝ) : ℝ := x - turns x * period
def slot (N x : ℝ) : ℤ := ⌊phase x / width N⌋
def anchor (N x : ℝ) : ℝ := slot N x * width N

theorem phase_bounds (x : ℝ) : 0 ≤ phase x ∧ phase x < period := by
  have h₀ : (turns x:ℝ) ≤ x/period := Int.floor_le _
  have h₁ : x/period < (turns x:ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ period_pos] at h₀
  rw [div_lt_iff₀ period_pos] at h₁
  unfold phase
  exact ⟨sub_nonneg.mpr h₀, by linarith only [h₁]⟩

theorem phase_periodic : Function.Periodic phase period := by
  intro x
  have ht : turns (x+period) = turns x + 1 := by
    rw [turns, add_div, div_self period_pos.ne', Int.floor_add_one]
    rfl
  rw [phase, phase, ht]
  push_cast
  ring

theorem anchor_close {N : ℝ} (hw : 0 < width N) (x : ℝ) :
    |anchor N x - phase x| ≤ width N := by
  have h₀ : (slot N x:ℝ) ≤ phase x / width N := Int.floor_le _
  have h₁ : phase x / width N < (slot N x:ℝ)+1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hw] at h₀
  rw [div_lt_iff₀ hw] at h₁
  unfold anchor
  exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₀,hw]⟩

def code (N x : ℝ) := (turns x, slot N x)

theorem measurable_code (N : ℝ) : Measurable (code N) := by
  have ht : Measurable turns := (measurable_id.div_const period).floor
  have hc : Measurable (fun a : ℤ => (a:ℝ)) := measurable_of_countable _
  have hp : Measurable phase := measurable_id.sub ((hc.comp ht).mul_const period)
  exact ht.prodMk (hp.div_const (width N)).floor

theorem finite_codes {N : ℝ} (hw : 0 < width N) (a b : ℝ) :
    ∃ S : Finset (ℤ × ℤ), ∀ x ∈ uIcc a b, code N x ∈ S := by
  have hmono : Monotone turns := fun _ _ h =>
    Int.floor_mono (div_le_div_of_nonneg_right h period_pos.le)
  refine ⟨Finset.Icc (turns (min a b)) (turns (max a b)) ×ˢ
    Finset.Icc (0:ℤ) ⌊period / width N⌋, ?_⟩
  intro x hx
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨⟨hmono hx.1,hmono hx.2⟩,?_,?_⟩
  · exact Int.floor_nonneg.mpr (div_nonneg (phase_bounds x).1 hw.le)
  · exact Int.floor_mono (div_le_div_of_nonneg_right (phase_bounds x).2.le hw.le)

theorem interval {N : ℝ} (hw : 0 < width N) (a b : ℝ)
    (f : ℤ × ℤ → ℝ → ℂ) (hf : ∀ i, Continuous (f i)) :
    IntervalIntegrable (fun x => f (code N x) x) volume a b := by
  obtain ⟨S,hS⟩ := finite_codes hw a b
  let g (i : ℤ × ℤ) := (code N ⁻¹' {i}).indicator (f i)
  have hi (i : ℤ × ℤ) : IntegrableOn (g i) (uIcc a b) volume :=
    (hf i).integrableOn_uIcc.indicator (measurable_code N (measurableSet_singleton i))
  have hs : IntegrableOn (fun x => ∑ i ∈ S, g i x) (uIcc a b) volume :=
    integrable_finsetSum S fun i _ => hi i
  refine (hs.congr_fun ?_ measurableSet_uIcc).intervalIntegrable
  intro x hx
  change (∑ i ∈ S, g i x) = f (code N x) x
  rw [Finset.sum_eq_single_of_mem (code N x) (hS x hx)]
  · exact Set.indicator_of_mem (show x ∈ code N ⁻¹' {code N x} from rfl) _
  · intro i _ hi
    exact Set.indicator_of_notMem (show x ∉ code N ⁻¹' {i} from Ne.symm hi) _

end Selection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Harmonic
end
