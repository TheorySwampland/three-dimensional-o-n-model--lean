module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Hidden
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Periodic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith

/-! The two rows of the transposed homogeneous equation force every bounded solution to vanish. The lower row eliminates the only fixed states before a weighted inverse is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Network
open Flow.Channel (rest coefficient)
open scoped InnerProductSpace Classical _root_.Ring Topology

variable {H K E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : H →L[ℝ] H} {f : K →L[ℝ] H} {g : H →L[ℝ] K}
    {D : K →L[ℝ] K} {e : E →L[ℝ] H} {q : ℝ}
    {Y : ℤ → K →L[ℝ] ℝ} {U : ℤ → H →L[ℝ] ℝ} {k : ℕ}

local notation "R₀" => rest t f g D

open InnerProductSpace (toDual toDual_symm_apply)
variable {Z : ℤ → E →L[ℝ] ℝ} {N : K →L[ℝ] E}

theorem eliminate (hu : ∀ n, HasSum (history t f g D k Y n) (U n))
    (he : ∀ n, HasSum (fun j : ℕ =>
      (Y (n+((k*(j+1):ℕ):ℤ))).comp (coefficient t f g D j)) (Y n + (Z n).comp N))
    (n : ℤ) :
    U n = (U (n+k)).comp t - (Z n).comp (N.comp g) := by
  have hl := (he n).unique (read_history hu n)
  ext1 x
  have hx : Y n (g x) + Z n (N (g x)) = U (n+k) (t (f (D (g x)))) :=
    congrArg (fun A : K →L[ℝ] ℝ => A (g x)) hl
  rw [unfold_history hu n]
  change Y n (g x) + U (n+k) (t (x-f (D (g x)))) = U (n+k) (t x) - Z n (N (g x))
  rw [map_sub,map_sub]
  linarith only [hx]

theorem lower_zero (h : Flow.Channel t f g D e q)
    (hN : Function.Surjective (N.comp (g.comp e)))
    (ht : ∀ n, U n = (U (n+k)).comp t - (Z n).comp (N.comp g))
    (hz : ∀ n, (U n).comp e = 0) (n : ℤ) : Z n = 0 := by
  ext1 x
  obtain ⟨a,rfl⟩ := hN x
  have h₀ (m : ℤ) : U m (e a) = 0 := congrArg (fun A : E →L[ℝ] ℝ => A a) (hz m)
  have h₁ : t (e a) = e a := congrArg (fun A : E →L[ℝ] H => A a) h.fixed
  have h₂ : U n (e a) = U (n+k) (t (e a)) - Z n (N (g (e a))) :=
    congrArg (fun A : H →L[ℝ] ℝ => A (e a)) (ht n)
  rw [h₁,h₀,h₀,zero_sub] at h₂
  exact neg_eq_zero.mp h₂.symm

variable [CompleteSpace H]

theorem annihilate (h : Flow.Channel t f g D e q) (hp : ∀ x, 0 ≤ ⟪x,t x⟫_ℝ)
    (hb : ∃ M, ∀ n, ‖U n‖ ≤ M)
    (hu : ∀ n, U n = (U (n+k)).comp t)
    (hz : ∀ n, (U n).comp e = 0) (n : ℤ) : U n = 0 := by
  let B (n : ℤ) := (toDual ℝ H).symm (U n)
  have he (m : ℤ) (x : H) : ⟪B m,x⟫_ℝ = U m x := toDual_symm_apply
  have hs (m : ℤ) : B m = t (B (m+k)) := by
    refine ext_inner_right ℝ fun x => ?_
    rw [h.adjoint,he,he,hu m]
    rfl
  obtain ⟨M,hM⟩ := hb
  have hB : ∃ M, ∀ m, ‖B m‖ ≤ M :=
    ⟨M,fun m => ((toDual ℝ H).symm.norm_map _).trans_le (hM m)⟩
  obtain ⟨u,hu⟩ := h.exhaust (B n) (fixed h.adjoint hp k B hB hs n)
  have hz' : ⟪B n,B n⟫_ℝ = 0 := by
    rw [he,hu]
    exact congrArg (fun A : E →L[ℝ] ℝ => A u) (hz n)
  ext1 x
  rw [← he,inner_self_eq_zero.mp hz',inner_zero_left]
  rfl

set_option maxHeartbeats 1600000 in
theorem unique (h : Flow.Channel t f g D e q)
    (hp : ∀ x, 0 ≤ ⟪x,t x⟫_ℝ) (hN : Function.Surjective (N.comp (g.comp e)))
    (hb : ∃ C, ∀ n, ‖Y n‖ ≤ C)
    (he : ∀ n, HasSum (fun j : ℕ =>
      (Y (n+((k*(j+1):ℕ):ℤ))).comp (coefficient t f g D j)) (Y n + (Z n).comp N))
    (hv : ∀ n, HasSum (fun j : ℕ =>
      (Y (n+((k*j:ℕ):ℤ))).comp (g.comp ((R₀^j).comp e))) 0) :
    ∀ n, Y n = 0 ∧ Z n = 0 := by
  obtain ⟨U,hm,hu⟩ := hidden h k hb
  have hz (n : ℤ) : (U n).comp e = 0 := (test_history hu e n).unique (hv n)
  have ht := eliminate hu he
  have h₁ := lower_zero h hN ht hz
  have h₂ (n : ℤ) : U n = (U (n+k)).comp t := by
    rw [ht n,h₁ n,ContinuousLinearMap.zero_comp,sub_zero]
  have h₃ := annihilate h hp hm h₂ hz
  intro n
  have h₄ := (he n).unique (read_history hu n)
  rw [h₁ n,h₃ _,ContinuousLinearMap.zero_comp,ContinuousLinearMap.zero_comp,add_zero] at h₄
  exact ⟨h₄,h₁ n⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
