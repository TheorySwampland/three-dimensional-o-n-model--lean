module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Jet

/-! # Iterated derivatives in the two endpoint directions -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

open scoped ENNReal

namespace Jet

variable {u v z : Space} {r : ℝ≥0∞} {f : Entries}

theorem System.transpose (h : System f u v) : System (fun i j => f j i) v u :=
  ⟨fun i j => h.analytic j i, fun i j => h.second j i, fun i j => h.first j i⟩

private theorem step {n : ℕ} {w : Fin (n+1) → Space} {g k : Space → ℝ}
    (hg : AnalyticAt ℝ g z) (hz : z ≠ 0)
    (he : ∀ y ≠ 0, iteratedFDeriv ℝ n g y (Fin.tail w) = k y) :
    iteratedFDeriv ℝ (n+1) g z w = fderiv ℝ k z (w 0) := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n g) z :=
    (hg.contDiffAt (n := ↑(n+1))).differentiableAt_iteratedFDeriv (by exact_mod_cast n.lt_succ_self)
  rw [hd.iteratedFDeriv_succ_apply_left']
  have he' : (fun y => iteratedFDeriv ℝ n g y (Fin.tail w)) =ᶠ[𝓝 z] k :=
    (eventually_ne_nhds hz).mono he
  rw [he'.fderiv_eq]

theorem System.left (h : System f u v) (j n : ℕ) (hz : z ≠ 0) :
    iteratedFDeriv ℝ n (f 0 j) z (fun _ => u) = f n j z := by
  induction n generalizing z with
  | zero => exact iteratedFDeriv_zero_apply _
  | succ n ih =>
    refine (step (h.analytic _ _ _ hz) hz (fun y hy => ih hy)).trans ?_
    exact h.first _ _ _ hz

theorem System.right (h : System f u v) (i n : ℕ) (hz : z ≠ 0) :
    iteratedFDeriv ℝ n (f i 0) z (fun _ => v) = f i n z :=
  h.transpose.left i n hz

theorem System.mixed (h : System f u v) (n m : ℕ) {D : ℝ} (hu : ‖u‖ ≤ D) (hv : ‖v‖ ≤ D) :
    ∃ w : Fin (n+m) → Space, (∀ i, ‖w i‖ ≤ D) ∧
      ∀ y ≠ 0, iteratedFDeriv ℝ (n+m) (f 0 0) y w = f n m y := by
  induction m with
  | zero => exact ⟨fun _ => u, fun _ => hu, fun _ hy => h.left _ _ hy⟩
  | succ m ih =>
    obtain ⟨w,hw,he⟩ := ih
    refine ⟨Fin.cons v w, ?_, fun y hy => ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hv
      | succ i => simpa using hw i
    · refine (step (n := n+m) (k := f n m) (h.analytic _ _ _ hy) hy ?_).trans ?_
      · simpa only [Fin.tail_cons] using! he
      · simpa only [Fin.cons_zero] using h.second n m y hy

theorem System.left_sum (h : System f u v) (j : ℕ) (hz : z ≠ 0)
    (hg : Series (f 0 j) z r) (hu : (‖u‖₊ : ℝ≥0∞) < r) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * f n j z) (f 0 j (z+u)) := by
  obtain ⟨p,hp⟩ := hg
  have he : u ∈ Metric.eball 0 r := by simpa [eNorm_eq_nnNorm] using hu
  simpa only [h.left _ _ hz, smul_eq_mul] using hp.hasSum_iteratedFDeriv he

end Jet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
