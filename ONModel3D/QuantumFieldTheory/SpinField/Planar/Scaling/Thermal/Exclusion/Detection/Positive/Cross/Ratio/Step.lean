module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.System

/-! The transfer at an arbitrary positive time is the conjugate of
the unit step by a dilation. The radial terminal map has dense range
on the full physical space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio

open Filter Function
open scoped Topology
open ContinuousLinearMap (adjoint)
open Selection.Threshold (Fiber level)
open Mixing (Advances RegularHeat multiplier transition)
open Delete.Exterior (Motion System)

variable {ι : Type*} {l : Filter ι} {N p : ι → ℕ} {P : Fiber} [CompleteSpace P.E]
  {A B : Frame P l} {G : Motion P} {x y z : P.E} {s t : ℝ} {J : ℕ} {b : ℝ}

omit [CompleteSpace P.E] in
theorem unique [l.NeBot] (h : Advances A B p x y) (h' : Advances A B p x z) :
    y = z := by
  have hc := Tendsto.add h h'
  rw [add_zero] at hc
  have hu : Tendsto (fun i => ‖B.lift i (y-z)‖) l (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hc
    rw [map_sub,← dist_eq_norm]
    exact (dist_triangle _ _ _).trans (add_le_add (dist_comm _ _).le le_rfl)
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique (B.norm _) hu))

def step (G : Motion P) (t : ℝ) : P.E →L[ℝ] P.E :=
  (G.L t).comp (G.H.comp (G.L t⁻¹))

theorem one (G : Motion P) (x : P.E) : step G 1 x = G.H x := by
  simp only [step,ContinuousLinearMap.comp_apply,inv_one,G.identity]

theorem dilate (G : Motion P) (ht : 0 < t) (x : P.E) :
    G.L t⁻¹ (G.L t x) = x := by
  rw [G.product _ (by positivity) _ ht,inv_mul_cancel₀ ht.ne',G.identity]

theorem scale_injective (G : Motion P) (ht : 0 < t) : Injective (G.L t) :=
  LeftInverse.injective (g := G.L t⁻¹) (dilate G ht)

theorem injective (G : Motion P) (ht : 0 < t) : Injective (step G t) :=
  (scale_injective G ht).comp (G.injective.comp (scale_injective G (inv_pos.mpr ht)))

theorem dense (G : Motion P) (ht : 0 < t) : DenseRange (G.terminal t) := by
  have hJ : Injective G.J := LeftInverse.injective (g := G.J) G.twice
  have ha : Injective (adjoint (G.terminal t)) := by
    intro v w he
    rw [G.pull ht,G.pull ht] at he
    exact scale_injective G (by positivity) (hJ (G.injective (hJ he)))
  simpa only [ContinuousLinearMap.adjoint_adjoint] using Mixing.pull_dense ha

theorem shift (G : Motion P) (hs : 0 < s) (ht : 0 < t) (x : P.E) :
    G.L s (G.terminal t x) = G.terminal (s*t) x := by
  simp only [Motion.terminal,ContinuousLinearMap.comp_apply]
  rw [G.product _ hs _ (by positivity),show s*(2*t) = 2*(s*t) by ring]

theorem covariant (G : Motion P) (hs : 0 < s) (ht : 0 < t) (x : P.E) :
    step G (s*t) (G.L s x) = G.L s (step G t x) := by
  simp only [step,ContinuousLinearMap.comp_apply]
  rw [G.product _ (by positivity) _ hs,G.product _ hs _ ht,
    show (s*t)⁻¹*s = t⁻¹ by field_simp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio
end
