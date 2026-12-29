module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Tilt
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Hard avoidance as the large-dose limit. All events are tested
against the same unnormalised ordinary bridge on the full finite box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open MeasureTheory Filter
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge NonGaussian.Bridge.Chain
open Equator.Window.Bridge.Transit (tilt measurable_tilt)
open scoped ENNReal Classical Topology

variable {Λ : Finset Site}
local notation "G" => freeGraph betaChi_pos.le Λ

def avoid (S : Finset ↥Λ) : Set (Finset ↥Λ) := {s | Disjoint s S}

def dose (S : Finset ↥Λ) (n : ℕ) (x : ↥Λ) : ℝ := if x ∈ S then n else 0

theorem dose_nonneg (S : Finset ↥Λ) (n : ℕ) : 0 ≤ dose S n := by
  intro x
  simp [dose]
  split <;> simp

theorem tilt_eq (S : Finset ↥Λ) (n : ℕ) (r : ↥Λ → ℝ) :
    tilt (dose S n) r = ENNReal.ofReal (Real.exp (-((n:ℝ) * ∑ x ∈ S, (1 - r x)))) := by
  have hs : Finset.univ.filter (fun x => x ∈ S) = S := by ext; simp
  simp only [tilt,dose,ite_mul,zero_mul,← Finset.sum_filter,hs,Finset.mul_sum]

theorem tilt_le (S : Finset ↥Λ) (n : ℕ) {r : ↥Λ → ℝ} (hr : r ≤ 1) :
    tilt (dose S n) r ≤ 1 := by
  rw [tilt_eq]
  exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun x _ => sub_nonneg.mpr (hr x)))))

theorem tilt_avoid (S : Finset ↥Λ) {r : ↥Λ → ℝ} (hr : r ≤ 1) :
    Tendsto (fun n => tilt (dose S n) r) atTop
      (𝓝 ((event 1 (avoid S)).indicator (fun _ => 1) r)) := by
  simp_rw [tilt_eq]
  by_cases h : r ∈ event 1 (avoid S)
  · have hz : ∑ x ∈ S, (1-r x) = 0 := by
      refine Finset.sum_eq_zero fun x hx => sub_eq_zero.mpr (le_antisymm (not_lt.mp ?_) (hr x))
      exact fun hl => Finset.disjoint_left.mp (show Disjoint (seen 1 r) S from h)
        ((mem_seen _ _ _).mpr hl) hx
    rw [Set.indicator_of_mem h]
    simp [hz]
  rw [Set.indicator_of_notMem h]
  obtain ⟨x,hx,hs⟩ := Finset.not_disjoint_iff.mp (show ¬ Disjoint (seen 1 r) S from h)
  have hp : 0 < ∑ i ∈ S, (1-r i) :=
    Finset.sum_pos' (fun i _ => sub_nonneg.mpr (hr i))
      ⟨x,hs,sub_pos.mpr ((mem_seen _ _ _).mp hx)⟩
  simpa only [Function.comp_apply,ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hp))

theorem probe_limit (a b : ↥Λ) (E : Set (Finset ↥Λ)) (S : Finset ↥Λ) :
    Tendsto (fun n => act (probe a b E) (Z G * tilt (dose S n)) 1) atTop
      (𝓝 (Z G 1 * sample 1 a b (E ∩ avoid S))) := by
  simp_rw [probe_law _ _ _ _ (measurable_tilt _)]
  refine ((ENNReal.continuous_const_mul (Z_top G 1)).tendsto _).comp ?_
  let T := {h : History ↥Λ | h 0 ∈ event 1 (E ∩ avoid S)}
  have hm : MeasurableSet T := (measurable_event _ _).preimage (measurable_pi_apply 0)
  rw [sample_law]
  change Tendsto _ _ (𝓝 (Marked.law G 1 a b T))
  rw [← setLIntegral_one,← lintegral_indicator hm]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    (fun n => ((measurable_tilt _).indicator (measurable_event _ _)).comp
      (measurable_pi_apply 0)) ?_ ?_ ?_
  · intro n
    filter_upwards [Marked.law_bound G a b zero_le_one] with h hh
    by_cases he : h 0 ∈ event 1 E
    · rw [Set.indicator_of_mem he]
      exact tilt_le S n hh.2
    rw [Set.indicator_of_notMem he]
    exact zero_le
  · rw [lintegral_one,Marked.law_mass _ _ _ zero_le_one]
    exact ENNReal.ofReal_ne_top
  filter_upwards [Marked.law_bound G a b zero_le_one] with h hh
  by_cases he : h 0 ∈ event 1 E
  · simp_rw [Set.indicator_of_mem he]
    have he' : h ∈ T ↔ h 0 ∈ event 1 (avoid S) := and_iff_right he
    simpa only [Set.indicator,he'] using tilt_avoid S hh.2
  have ho : h ∉ T := fun hm => he hm.1
  simp [Set.indicator_of_notMem he,Set.indicator_of_notMem ho]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
