module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Expansion

/-!
# Differentiation of the exterior magnetic coordinates

Prepending a fixed point shifts every differentiated slot by one.
The same shift works for forward lattice differences and for ordinary
derivatives.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact

open Critical Filter QFTInfra.Foundation Metric
open Construction Construction.Difference
open scoped Topology ContDiff


variable {m : ℕ} {y : Config 2 m}

/-- Skip the new first slot in every differentiated position. -/
def liftIndex (I : List (Fin m × Fin 3)) : List (Fin (m+1) × Fin 3) :=
  I.map fun p => (p.1.succ, p.2)

theorem differences_cons (b : Spacing) (I : List (Fin m × Fin 3))
    (F : (Fin (m+1) → Site) → ℝ) (x : Site) (v : Fin m → Site) :
    differences b I (fun w => F (Fin.cons x w)) v =
      differences b (liftIndex I) F (Fin.cons x v) := by
  induction I generalizing v with
  | nil => rfl
  | cons p I ih =>
    have h : Fin.cons x (v + Pi.single p.1 (Pi.single p.2 1)) =
        (Fin.cons x v : Fin (m+1) → Site) + Pi.single p.1.succ (Pi.single p.2 1) := by
      funext i
      cases i using Fin.cases <;> simp [Pi.single_apply]
    have step {d : ℕ} (G : (Fin d → Site) → ℝ) (u : Fin d → Site)
        (q : Fin d × Fin 3) (J : List (Fin d × Fin 3)) :
        differences b (q::J) G u =
          (differences b J G (u + Pi.single q.1 (Pi.single q.2 1)) - differences b J G u) /
            b.val := rfl
    rw [show liftIndex (p::I) = (p.1.succ,p.2)::liftIndex I from rfl, step, step,
      ih, ih, h]

theorem analytic_derivatives {F : Config 2 m → ℝ} (hF : AnalyticAt ℝ F y)
    (I : List (Fin m × Fin 3)) : AnalyticAt ℝ (derivatives I F) y := by
  induction I with
  | nil => exact hF
  | cons p I ih =>
    let v := (Pi.single p.1 (Pi.single p.2 1) : Config 2 m)
    exact ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp ih.fderiv

def prependLinear (m : ℕ) : Config 2 m →L[ℝ] Config 2 (m+1) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => Fin.cons 0 y
    map_add' := by
      intro u v
      funext i
      cases i using Fin.cases <;> simp
    map_smul' := by
      intro t v
      funext i
      cases i using Fin.cases <;> simp }

theorem prepend_eq (x : Point 2) :
    (fun y : Config 2 m => (Fin.cons x y : Config 2 (m+1))) =
      fun y => Fin.cons x (0 : Config 2 m) + prependLinear m y := by
  funext u i
  change _ = (Fin.cons x (0 : Config 2 m) + Fin.cons (0 : Point 2) u : Config 2 (m+1)) i
  cases i using Fin.cases <;> simp

theorem prepend_analytic (x : Point 2) (y : Config 2 m) :
    AnalyticAt ℝ (fun v : Config 2 m => (Fin.cons x v : Config 2 (m+1))) y := by
  rw [prepend_eq]
  exact analyticAt_const.add ((prependLinear m).analyticAt _)

theorem derivatives_cons {F : Config 2 (m+1) → ℝ} {x : Point 2}
    (hF : AnalyticAt ℝ F (Fin.cons x y)) (I : List (Fin m × Fin 3)) :
    derivatives I (fun v => F (Fin.cons x v)) y =
      derivatives (liftIndex I) F (Fin.cons x y) := by
  induction I generalizing y with
  | nil => rfl
  | cons p I ih =>
    have he : derivatives I (fun v => F (Fin.cons x v)) =ᶠ[𝓝 y]
        (derivatives (liftIndex I) F ∘ fun v => Fin.cons x v) :=
      ((prepend_analytic x y).continuousAt.eventually hF.eventually_analyticAt).mono
        fun _ hv => ih hv
    have hc : HasFDerivAt (fun v : Config 2 m => (Fin.cons x v : Config 2 (m+1)))
        (prependLinear m) y := by
      rw [prepend_eq]
      exact (prependLinear m).hasFDerivAt.const_add _
    have ht : prependLinear m (Pi.single p.1 (Pi.single p.2 1)) =
        Pi.single p.1.succ (Pi.single p.2 1) := by
      funext i
      change (Fin.cons (0 : Point 2) (Pi.single p.1 (Pi.single p.2 1) : Config 2 m) :
        Config 2 (m+1)) i = _
      cases i using Fin.cases <;> simp [Pi.single_apply]
    change fderiv ℝ (derivatives I (fun v => F (Fin.cons x v))) y
        (Pi.single p.1 (Pi.single p.2 1)) =
      fderiv ℝ (derivatives (liftIndex I) F) (Fin.cons x y)
        (Pi.single p.1.succ (Pi.single p.2 1))
    have hg := (analytic_derivatives hF (liftIndex I)).differentiableAt.hasFDerivAt
    rw [he.fderiv_eq, (hg.comp y hc).fderiv, ContinuousLinearMap.comp_apply, ht]

theorem derivatives_sum {ι : Type} [Fintype ι] (c : ι → ℝ) (F : ι → Config 2 m → ℝ)
    (hF : ∀ i, AnalyticAt ℝ (F i) y) (I : List (Fin m × Fin 3)) :
    derivatives I (fun z => ∑ i, c i * F i z) y = ∑ i, c i * derivatives I (F i) y := by
  induction I generalizing y with
  | nil => rfl
  | cons p I ih =>
    have he : derivatives I (fun z => ∑ i, c i * F i z) =ᶠ[𝓝 y]
        fun z => ∑ i, c i * derivatives I (F i) z :=
      (eventually_all.mpr fun i => (hF i).eventually_analyticAt).mono fun _ hz => ih hz
    have hd (i) := (analytic_derivatives (hF i) I).differentiableAt
    change fderiv ℝ (derivatives I (fun z => ∑ i, c i * F i z)) y
        (Pi.single p.1 (Pi.single p.2 1)) = _
    rw [he.fderiv_eq, fderiv_fun_sum (fun i _ => (hd i).const_mul (c i)),
      sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_const_mul (hd i)]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact
end
