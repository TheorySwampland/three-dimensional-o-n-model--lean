module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Expression

/-!
# Successive special conformal derivatives as finite coordinate expressions

Resolve the special conformal vector field in position coordinates.
All coefficients are smooth. Iteration differentiates both the
coefficients and the magnetic kernel.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active

open Critical Filter QFTInfra.Foundation Metric
open Construction Construction.Difference
open scoped Topology ContDiff
open Insertion.Radial (special specialCoefficient)


namespace Expr

variable {m : ℕ} {F : Config 2 m → ℝ} {y : Config 2 m}

theorem coordinates (L : Config 2 m →L[ℝ] ℝ) (v : Config 2 m) :
    L v = ∑ i, ∑ j, v i j * L (axis (i,j)) := by
  have he : (∑ i, ∑ j, v i j • axis (i,j)) = v := by
    funext a b
    simp only [axis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · simp [Pi.single_apply]
    · intro i _ hne
      simp [Ne.symm hne]
    · simp
  exact (congrArg L he).symm.trans (by simp only [map_sum, map_smul, smul_eq_mul])

theorem special_entry (i : Fin 3) (j : Fin m) (a : Fin 3) :
    ContDiff ℝ ∞ (fun v : Config 2 m => special v i j a) :=
  contDiff_pi.mp (contDiff_pi.mp (Visitor.special_smooth i) j) a

def axisAction (P : Expr m) (Δ : ℝ) (i : Fin 3) : Expr m :=
  .add (.sum fun j : Fin m => .sum fun a : Fin 3 =>
    .mul _ (special_entry i j a) (P.step (j,a)))
    (.mul _ (Visitor.coefficient_smooth Δ i) P)

theorem axisAction_eval (P : Expr m) (h : AnalyticAt ℝ F y) (Δ : ℝ) (i : Fin 3) :
    (P.axisAction Δ i).eval F y = Visitor.act Δ i (P.eval F) y := by
  simp only [axisAction, eval, step_eval _ h, Visitor.act]
  rw [coordinates (fderiv ℝ (P.eval F) y) (special y i)]

def iterate (m : ℕ) (Δ : ℝ) : List (Point 2) → Expr m
  | [] => .term []
  | b::ds => .sum fun i : Fin 3 =>
      .mul (fun _ => b i) contDiff_const ((iterate m Δ ds).axisAction Δ i)

theorem iterate_eval (h : AnalyticAt ℝ F y) (Δ : ℝ) (ds : List (Point 2)) :
    (iterate m Δ ds).eval F y = Visitor.actions Δ ds F y := by
  induction ds generalizing y with
  | nil => rfl
  | cons b ds ih =>
    have he : (iterate m Δ ds).eval F =ᶠ[𝓝 y] Visitor.actions Δ ds F :=
      h.eventually_analyticAt.mono fun _ hv => ih hv
    simp only [iterate, eval, axisAction_eval _ h, Visitor.actions_cons]
    exact Visitor.differential_congr Δ b he

theorem actions_tendsto {ι : Type*} {f : Filter ι}
    {G : ι → Config 2 m → ℝ} {u : ι → Config 2 m}
    (hF : AnalyticAt ℝ F y) (hG : ∀ᶠ j in f, AnalyticAt ℝ (G j) (u j))
    (hu : Tendsto u f (𝓝 y))
    (hg : ∀ I, Tendsto (fun j => derivatives I (G j) (u j)) f (𝓝 (derivatives I F y)))
    (Δ : ℝ) (ds : List (Point 2)) :
    Tendsto (fun j => Visitor.actions Δ ds (G j) (u j)) f (𝓝 (Visitor.actions Δ ds F y)) := by
  rw [← iterate_eval hF Δ ds]
  exact ((iterate m Δ ds).tendsto_eval hu hg).congr' (hG.mono fun _ hh => iterate_eval hh Δ ds)

end Expr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active
end
