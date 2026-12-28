module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Bump

/-! The tagged reader uses one additional scalar window in both
colors. Its projection onto the original coordinates is linear. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag

open Critical
open UniqueCFT.Report (Law)

variable {I A : Type} [Fintype I] [Fintype A] (e : Gain)

abbrev Vector (I : Type) := I × Fin 2 → ℝ

def tests (ψ : RealTest) (f : I → RealTest) : Option I → RealTest
  | none => ψ
  | some i => f i

omit [Fintype I] in
theorem tests_zero {ψ : RealTest} {f : I → RealTest}
    (hψ : ∀ x, 1/2 < ‖x‖ → ψ x = 0) (hf : ∀ i x, 1/2 < ‖x‖ → f i x = 0) :
    ∀ k x, 1/2 < ‖x‖ → tests ψ f k x = 0 := by
  rintro (_|i)
  · exact hψ
  exact hf i

def source (x : Vector (Option I)) : Vector I := fun k => x (some k.1,k.2)

def extra (x : Vector (Option I)) : Fin 2 → ℝ := fun j => x (none,j)

theorem source_analytic (x : Vector (Option I)) : AnalyticAt ℝ source x := by
  rw [analyticAt_pi_iff]
  exact fun k => (ContinuousLinearMap.proj (some k.1,k.2) :
    Vector (Option I) →L[ℝ] ℝ).analyticAt x

theorem extra_analytic (x : Vector (Option I)) : AnalyticAt ℝ extra x := by
  rw [analyticAt_pi_iff]
  exact fun j => (ContinuousLinearMap.proj (none,j) : Vector (Option I) →L[ℝ] ℝ).analyticAt x

variable (R : Vector I → Law A) (t : ℝ)

def channel (x : Vector (Option I)) : Law (A × Bits) :=
  e.response (R 0) (R (source x)) t (extra x)

omit [Fintype I] in
theorem channel_continuous (hR : ∀ a, Continuous fun x => (R x).mass a) (w : A × Bits) :
    Continuous fun x => (channel e R t x).mass w :=
  e.response_continuous (R 0) (T := fun x => R (source x))
    (fun a => (hR a).comp (continuous_pi fun _ => continuous_apply _))
    (continuous_pi fun _ => continuous_apply _) _ w

theorem channel_analytic (hR : ∀ a x, AnalyticAt ℝ (fun y => (R y).mass a) x)
    (w : A × Bits) (x : Vector (Option I)) :
    AnalyticAt ℝ (fun y => (channel e R t y).mass w) x :=
  e.response_analytic (R 0) (T := fun y => R (source y))
    (fun a => (hR a _).comp (source_analytic x)) (extra_analytic x) _ w

omit [Fintype I] in
theorem channel_lower : ∃ a : ℝ, 0 < a ∧ ∀ x w, a ≤ (channel e R t x).mass w := by
  obtain ⟨a,ha,h⟩ := e.response_lower (R 0)
  exact ⟨a,ha,fun x w => h (R (source x)) t (extra x) w⟩

omit [Fintype I] in
theorem channel_mean (x : Vector (Option I)) (j : Fin 2) :
    (channel e R t x).mean (mark j) = e.val * Real.sin (t * x (none,j)) :=
  e.response_mean (R 0) _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag
end
