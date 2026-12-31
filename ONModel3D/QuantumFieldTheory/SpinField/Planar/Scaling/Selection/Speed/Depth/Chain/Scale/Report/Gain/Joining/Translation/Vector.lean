module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Term
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Precision
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Precision
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The term comparison uses the same local finite iterates as the microscopic menu. Testing against unit linear forms suffices even for Banach-valued activities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Acceleration (Approximation)
open Real (exp log)
open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s K B c : ℝ} {m k : ℕ} {x z : E}

/-- A common coefficient is read at the same iteration on the two meshes.
The reading functions and the finite approximants may depend on the dual test. -/
def DualMatch (m k : ℕ) (s K : ℝ) (x z : E) : Prop :=
  ∀ ℓ : E →L[ℝ] ℝ, ‖ℓ‖ ≤ 1 → ∃ (v w : ℂ → ℂ) (a b : ℕ → ℂ → ℂ) (j : ℕ), j ≤ k ∧
    Approximation s K v a ∧ Approximation s K w b ∧
    (∀ t ∈ ball (0:ℂ) s, ‖v t‖ ≤ K ∧ ‖w t‖ ≤ K) ∧
    jet v j = ℓ x ∧ jet w j = ℓ z ∧ jet (a (m/4)) j = jet (b (m/4)) j

theorem DualMatch.scalar (h : DualMatch m k s K x z)
    (hs : 0 < s) (hv : s/2 ≤ 1) (hK : 0 ≤ K) (hB : 4*K/(s/2)^k ≤ B)
    (hc : c ≤ log 2/4) {ℓ : E →L[ℝ] ℝ} (hℓ : ‖ℓ‖ ≤ 1) :
    |ℓ x| ≤ B ∧ |ℓ z| ≤ B ∧ |ℓ x - ℓ z| ≤ B * exp (-c*m) := by
  obtain ⟨f,g,a,b,j,hj,ha,hb,hu,hf,hg,he⟩ := h ℓ hℓ
  rw [← hf,← hg]
  have hp := half_pos hs
  have hr := half_lt_self hs
  have hl := pow_le_pow_of_le_one hp.le hv hj
  have hh : K / (s/2)^j ≤ B := by
    refine le_trans ?_ hB
    exact div_le_div₀ (by positivity) (le_mul_of_one_le_left hK (by norm_num)) (by positivity) hl
  refine ⟨(jet_le ha.smooth hp hr (fun t ht => (hu t (sphere_subset_ball hr ht)).1) _).trans hh,
    (jet_le hb.smooth hp hr (fun t ht => (hu t (sphere_subset_ball hr ht)).2) _).trans hh,?_⟩
  refine (ha.compare hb hs he).trans ?_
  refine (mul_le_mul_of_nonneg_left (Acceleration.Approximation.fourth m)
    (by positivity : 0 ≤ 2*K/(s/2)^j)).trans ?_
  rw [← mul_assoc,show 2*K/(s/2)^j * 2 = 4*K/(s/2)^j by ring]
  exact mul_le_mul ((div_le_div_of_nonneg_left (by positivity) (by positivity) hl).trans hB)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) (Nat.cast_nonneg _)))
    (Real.exp_pos _).le ((by positivity : 0 ≤ 4*K/(s/2)^k).trans hB)

theorem DualMatch.norm (h : DualMatch m k s K x z)
    (hs : 0 < s) (hv : s/2 ≤ 1) (hK : 0 ≤ K) (hB : 4*K/(s/2)^k ≤ B)
    (hc : c ≤ log 2/4) : ‖x‖ ≤ B ∧ ‖z‖ ≤ B ∧ ‖x-z‖ ≤ B * exp (-c*m) := by
  obtain ⟨f,hf,he⟩ := exists_dual_vector'' ℝ x
  obtain ⟨g,hg,hh⟩ := exists_dual_vector'' ℝ z
  obtain ⟨l,hl,ha⟩ := exists_dual_vector'' ℝ (x-z)
  rw [map_sub] at ha
  change f x = ‖x‖ at he
  change g z = ‖z‖ at hh
  change l x - l z = ‖x-z‖ at ha
  rw [← he,← hh,← ha]
  exact ⟨(le_abs_self _).trans (h.scalar hs hv hK hB hc hf).1,
    (le_abs_self _).trans (h.scalar hs hv hK hB hc hg).2.1,
    (le_abs_self _).trans (h.scalar hs hv hK hB hc hl).2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
