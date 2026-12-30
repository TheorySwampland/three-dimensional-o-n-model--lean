module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Retain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Domination

/-! On the retained sample every fine marginal satisfies the trial hypothesis with factor twice the original. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Finset Reference Reflect
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Reflect.Trial (Admissible payment payment_mono payment_add payment_sum payment_sum_le)
open scoped Classical

variable {Ω Θ U V : Type} [Fintype Ω] [Fintype Θ] [Fintype V] [Nonempty U] [MeasurableSpace U]
    {R' R L' L l : ℕ} {J : Joint Ω Θ U V R' R} {T : Θ → Pairing V Ω R}
    {ξ : Word V (8*R) → Word V (8*R) → ℝ} {p : Letters U} {D B : ℝ}
    {t : Θ} {x w : Ω} {i : Site}

omit [Nonempty U] [MeasurableSpace U] in
theorem cost_zero (θ : Law Θ) (T : Θ → Pairing V Ω R)
    (ξ : Word V (8*R) → Word V (8*R) → ℝ) :
    cost θ T ξ (fun _ _ _ => 0) = 0 := by
  simp only [cost,run,Sample.constant,Law.mean_const,payment,mul_zero,sum_const_zero]

variable [Fintype U]

theorem retained_row (hξ : ∀ y z, 0 ≤ ξ y z) (hD : 0 ≤ D)
    (hi : i ∈ box (3*R'+2*L')) (u : Word U l) :
    ∑ x with slice i l x = u, ∑ w, mapped J.θ T ξ J.X (J.keep T ξ p D L' L l B) x w ≤
    (2*D) * entries p (box l) u := by
  rw [mapped_row,mul_assoc]
  by_cases hu : marginal J.θ T ξ (slice i l ∘ J.X) u ≤ 2*(D * entries p (box l) u)
  · refine le_trans ?_ hu
    refine cost_mono hξ fun _ _ _ _ x _ _ => ?_
    by_cases he : slice i l (J.X x) = u
    · simp only [Function.comp_apply,ite_eq_left he]
      exact Joint.keep_le
    simp only [Function.comp_apply,ite_eq_right he,le_refl]
  refine le_trans ?_ (mul_nonneg zero_le_two (mul_nonneg hD MeasureTheory.measureReal_nonneg))
  refine le_trans ?_ (cost_zero J.θ T ξ).le
  refine cost_mono hξ fun _ _ _ t x w _ => ?_
  split
  next he =>
    have hn : ¬ J.violations T ξ p D L' L l B t x w < 1 :=
      fun hs => hu (he ▸ Joint.within_density hs hi)
    rw [Joint.keep,ite_eq_right hn]
  exact le_rfl

namespace Stage

variable [Nonempty V] [MeasurableSpace V] {M' M : ℕ} {q : Letters V}
    {F : ∀ s, Word U s → ℝ} {G : ∀ s, Word V s → ℝ} {a C ε H E : ℝ}
    (s : Stage J T p F q G L' L M' M a C ε H E)
    (hξ : Admissible q (M*L^4) (2*R) (3*R+2*L) D ξ)

include s hξ

theorem retained_column (hD : 0 ≤ D) (r : Θ → Ω → Ω → ℝ) (hr : ∀ t x w, r t x w ≤ 1)
    (v : Word U (8*R')) :
    ∑ u, mapped J.θ T ξ J.X r u v ≤ (2*D)*entries p (box (8*R')) v := by
  let f := fun (_ : Θ) w => if J.X w = v then (1:ℝ) else 0
  have hf (t : Θ) : J.Q.mean (f t) ≤ entries p (box (8*R')) v := by
    simp only [Law.mean,f,mul_ite,mul_one,mul_zero,← sum_filter,s.exact.fine,le_refl]
  rw [mapped_column]
  refine le_trans ?_ ((s.right_cost hξ hD f (fun _ _ => ite_nonneg zero_le_one le_rfl) hf).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hD one_le_two) MeasureTheory.measureReal_nonneg))
  refine cost_mono hξ.nonneg fun _ _ _ t x w _ => ?_
  unfold f
  split
  · exact hr _ _ _
  exact le_rfl

theorem retained (hD : 0 ≤ D) (B : ℝ) : Admissible p (M'*L'^4) (2*R') (3*R'+2*L') (2*D)
    (mapped J.θ T ξ J.X (J.keep T ξ p D L' L (M'*L'^4) B)) := by
  refine ⟨mapped_nonneg hξ.nonneg (fun _ _ _ => Joint.keep_nonneg),?_,
    s.retained_column hξ hD _ (fun _ _ _ => Joint.keep_le),?_⟩
  · intro u v hu
    obtain ⟨y,z,hy,t,x,w,hx,rfl,rfl⟩ := mapped_support hu
    exact s.draw.outer _ _ _ (hξ.outer _ _ hy) _ _ hx
  exact fun _ hi u => retained_row hξ.nonneg hD hi u

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end
