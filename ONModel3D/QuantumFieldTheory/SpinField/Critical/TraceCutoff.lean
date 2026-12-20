module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.RadialWindow
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PairTrace
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CompactControl

/-! Freeze the second position in a pair at the first position, with a
cutoff in the difference. On compact tests the resulting error has
uniformly bounded support and sup norm of order 1/s. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (exists_closedBall_tsupport_test)
open scoped Topology ContDiff NNReal

variable {f : Test 2 2} {s : ℕ}

def pairTrace (f : Test 2 2) (v : Point 2) : ℂ := f (fun _ => v)

theorem pairTrace_smooth (f : Test 2 2) : ContDiff ℝ ∞ (pairTrace f) :=
  (f.smooth ⊤).comp (contDiff_pi.mpr fun _ => contDiff_id)

theorem pairTrace_compact (hf : HasCompactSupport ⇑f) : HasCompactSupport (pairTrace f) := by
  obtain ⟨R,_,hR⟩ := exists_closedBall_tsupport_test hf
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Point 2) R)
  intro x hx
  have he := hR (subset_tsupport f (show f (fun _ => x) ≠ 0 from hx))
  rw [Metric.mem_closedBall,dist_zero_right] at he ⊢
  exact (norm_le_pi_norm (fun _ : Fin 2 => x) 0).trans he

def traceProduct (s : ℕ) (f : Test 2 2) (x : Config 2 2) : ℂ :=
  pairTrace f (x 0) * radialWindow s (x 1 - x 0)

theorem traceProduct_radius {R : ℝ} (hR : ∀ x, f x ≠ 0 → ‖x‖ ≤ R)
    {x : Config 2 2} (hx : traceProduct s f x ≠ 0) : ‖x‖ ≤ R + 1 := by
  have h0 := left_ne_zero_of_mul hx
  have h1 := radialWindow_support (right_ne_zero_of_mul hx)
  have h2 := hR (fun _ => x 0) h0
  have h3 := (norm_le_pi_norm (fun _ : Fin 2 => x 0) 0).trans h2
  have ht : ‖x 1-x 0‖ ≤ 1 := h1.trans (inv_le_one_of_one_le₀
    (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have hh : 0 ≤ R := (norm_nonneg _).trans h3
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · exact h3.trans (le_add_of_nonneg_right zero_le_one)
  · exact (norm_le_norm_sub_add (x 1) (x 0)).trans
      ((add_le_add ht h3).trans_eq (add_comm _ _))

theorem traceProduct_compact (s : ℕ) (hf : HasCompactSupport ⇑f) :
    HasCompactSupport (traceProduct s f) := by
  obtain ⟨R,hR⟩ := hf.isBounded.exists_norm_le
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R+1))
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact traceProduct_radius (f := f) (s := s) (fun y hy => hR _ (subset_tsupport _ hy)) hx

theorem traceProduct_smooth (s : ℕ) (f : Test 2 2) : ContDiff ℝ ∞ (traceProduct s f) :=
  ((pairTrace_smooth f).comp (contDiff_apply ℝ _ 0)).mul
    ((radialWindow_smooth s).comp ((contDiff_apply ℝ _ 1).sub (contDiff_apply ℝ _ 0)))

def traceCut (s : ℕ) (f : Test 2 2) (hf : HasCompactSupport ⇑f) : Test 2 2 :=
  (traceProduct_compact s hf).toSchwartzMap (traceProduct_smooth s f)

theorem traceCut_apply (s : ℕ) (hf : HasCompactSupport ⇑f) (x : Config 2 2) :
    traceCut s f hf x = pairTrace f (x 0) * radialWindow s (x 1-x 0) := rfl

theorem dist_pair_diag (x : Config 2 2) :
    dist x (fun _ => x 0) ≤ ‖x 1-x 0‖ := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  fin_cases i <;> simp

theorem pairCut_traceCut_le (s : ℕ) (hf : HasCompactSupport ⇑f)
    {K : ℝ≥0} (hk : LipschitzWith K f) (x : Config 2 2) :
    ‖(pairCut s 0 1 f - traceCut s f hf) x‖ ≤ (K:ℝ) * (s+1:ℝ)⁻¹ := by
  rw [sub_apply,pairCut_apply,traceCut_apply,mul_comm (pairTrace _ _),
    ← mul_sub,norm_mul]
  by_cases hx : radialWindow s (x 1-x 0) = 0
  · rw [hx,norm_zero,zero_mul]
    positivity
  refine (mul_le_of_le_one_left (norm_nonneg _) (radialWindow_bound s _)).trans ?_
  rw [← dist_eq_norm]
  exact hk.dist_le_mul_of_le ((dist_pair_diag x).trans (radialWindow_support hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
