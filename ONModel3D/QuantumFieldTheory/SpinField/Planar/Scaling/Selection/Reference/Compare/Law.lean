module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare.Varying
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coupling
import Mathlib.Tactic.Ring

/-! Reduce convergence of the base law to the action on one mass direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare

open Filter Real Meet Meet.Green Meet.Resolvent Meet.Posterior Meet.Trajectory Meet.Coupling
open scoped Topology

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {b : Base ι E F}

variable {X S U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {n : ι → ℕ} {m : F →L[ℝ] ℝ} {u : F}
    {A : E →L[ℝ] E} {B : E →L[ℝ] F} {C : F →L[ℝ] F}
    {D : F →L[ℝ] X} {δ a : ι → ℝ} {ρ K : ℝ}
    {P : E →L[ℝ] X} {T : Potential S U A P ρ K}
    {r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F))}

variable {f : ι → ℤ → F}

/-- The strict centered posterior alone has a backward Green kernel. -/
def backward (C : F →L[ℝ] F) :
    Mode (ContinuousLinearMap.id ℝ F) C (0 : F →L[ℝ] F) (1-‖C‖) 1 where
  stable _ := 0
  unstable := Green.evolve (ContinuousLinearMap.id ℝ F) C
  neutral := 0
  anchor := 0
  split _ := by simp [Green.evolve]
  forward _ _ := rfl
  backward _ _ := rfl
  right _ := rfl
  left _ := rfl
  stable_bound _ := by rw [norm_zero,one_mul]; exact (exp_pos _).le
  unstable_bound k := by
    have hc : ‖C‖ ≤ exp (-(1-‖C‖)) := by
      exact le_trans (by ring_nf; exact le_rfl) (add_one_le_exp _)
    exact (Green.evolve_bound (ContinuousLinearMap.id ℝ F) hc k).trans
      (mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le (exp_pos _).le)
  neutral_bound := by simp
  anchor_bound := by simp

theorem backward_limit [CompleteSpace F] [l.NeBot] (hc : ‖C‖ < 1)
    (hf : Mild l f)
    (he : ∀ i, ∃ y, Tendsto (fun s => C (f s (i+1)) - f s i) l (𝓝 y))
    (j : ℤ) : ∃ x, Tendsto (fun s => f s j) l (𝓝 x) :=
  two_sided (backward C) (sub_pos.mpr hc) zero_le_one hf ⟨0,tendsto_const_nhds⟩ he j

/-- Off the mass-zero subspace only the response of a single unit is
needed. The exact backward equation then determines the actual law limit. -/
theorem law [CompleteSpace F] [l.NeBot] (hm : Mass b m)
    (hc : ‖C.comp (remove m u)‖ < 1) (hQ : Mild l b.law)
    (hn : Tendsto n l atTop) (hd : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, ∀ i ∈ interval (n s),
      ‖C.comp (remove m u) - (baseline (b.posterior s i)).comp (remove m u)‖ ≤ δ s)
    (hu : ∀ i, ∃ x, Tendsto (fun s => baseline (b.posterior s i) u) l (𝓝 x))
    (j : ℤ) : ∃ x, Tendsto (fun s => b.law s j) l (𝓝 x) := by
  refine backward_limit hc hQ (fun i => ?_) j
  obtain ⟨x,hx⟩ := hu i
  have hb : ∀ᶠ s in l,
      ‖C.comp (remove m u) - (baseline (b.posterior s i)).comp (remove m u)‖ ≤ δ s := by
    filter_upwards [he,hn.eventually (eventually_ge_atTop i.natAbs)] with s hs hi
    exact hs i (member.mpr hi)
  have ht := (drift (B := fun s => C.comp (remove m u) -
    (baseline (b.posterior s i)).comp (remove m u)) hd hb (hQ.fixed (i+1))).sub hx
  refine ⟨_,ht.congr fun s => ?_⟩
  have h₀ : remove m u (b.law s (i+1)) = b.law s (i+1) - u := by
    change b.law s (i+1) - m (b.law s (i+1)) • u = _
    rw [hm.law,one_smul]
  simp only [_root_.sub_apply,ContinuousLinearMap.comp_apply,h₀,map_sub,b.exact]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare
end
