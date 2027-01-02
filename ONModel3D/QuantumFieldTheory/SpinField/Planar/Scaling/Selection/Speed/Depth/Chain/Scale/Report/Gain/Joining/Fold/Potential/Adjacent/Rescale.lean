module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Curve
import Mathlib.Tactic.Positivity

/-! Use interior sampling points for a centered or noncentered polynomial path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent

open Finset
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update.Power (Form extract extract_sum recover)
open Perturb (line slope)
open scoped Classical

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {m n d : ℕ} {f : ℝ → E} {P : E → F}

theorem Curve.sample (h : Curve n f) (j : ℕ) (c : ℝ) :
    extract n j (fun t => f (c*t)) = c^j • extract n j f := by
  let a (i : Fin (n+1)) := i.val
  let L (i : Fin (n+1)) := extract n i.val f
  have hb : ∀ i, a i ≤ n := fun i => Nat.le_of_lt_succ i.isLt
  have he : (fun t => f (c*t)) = fun t => ∑ i, t^a i • c^a i • L i := by
    funext t
    rw [h.entries (c*t)]
    simp only [a,L,mul_pow,smul_smul,mul_comm]
  rw [he,extract_sum hb]
  have hw : extract n j f = ∑ i with a i = j, L i := by
    exact (congrArg (extract n j) (funext h.entries)).trans (extract_sum hb L j)
  rw [hw,smul_sum]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem Curve.first (h : Curve n f) {c : ℝ} (hc : c ≠ 0) :
    extract n 1 f = c⁻¹ • ∑ i ∈ range (n+1),
      Actual.Update.Power.weight n 1 i • f (c*i) := by
  change _ = c⁻¹ • extract n 1 (fun t => f (c*t))
  rw [h.sample,pow_one,inv_smul_smul₀ hc]

def step (n : ℕ) : ℝ := (((n:ℝ)+1)*2)⁻¹

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem inside {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x v : X} (hx : ‖x‖ ≤ 1/2) (hv : ‖v‖ ≤ 1)
    {i : ℕ} (hi : i ∈ range (n+1)) :
    ‖x + (step n*i) • v‖ ≤ 1 := by
  have ht := step_pos n
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ step n*i)]
  have hs : step n*i ≤ 1/2 := by
    rw [step,inv_mul_le_iff₀ (by positivity),mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,mul_one]
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))).trans
      (le_add_of_nonneg_right zero_le_one)
  exact (add_le_add hx ((mul_le_of_le_one_right (by positivity) hv).trans hs)).trans (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent
end
