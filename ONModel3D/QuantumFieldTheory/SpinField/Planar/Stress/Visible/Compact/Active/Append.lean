module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Coordinate

/-!
# Restriction to a suffix of the magnetic word

Prefix spectators stay fixed when the partial derivative acts.
The affine inclusion moves a coordinate in the suffix to its index
in the full magnetic configuration.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active

open Critical Filter QFTInfra.Foundation Metric
open Construction Construction.Difference
open scoped Topology ContDiff


variable {k m : ℕ} {y : Config 2 m}

def skip (k : ℕ) (I : List (Fin m × Fin 3)) : List (Fin (k+m) × Fin 3) :=
  I.map fun p => (Fin.natAdd k p.1, p.2)

def appendLinear (k m : ℕ) : Config 2 m →L[ℝ] Config 2 (k+m) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => Fin.append 0 y
    map_add' := by
      intro u v
      funext i
      cases i using Fin.addCases <;> simp
    map_smul' := by
      intro t v
      funext i
      cases i using Fin.addCases <;> simp }

theorem append_eq (x : Config 2 k) :
    (fun y : Config 2 m => (Fin.append x y : Config 2 (k+m))) =
      fun y => Fin.append x (0 : Config 2 m) + appendLinear k m y := by
  funext u i
  change _ = (Fin.append x (0 : Config 2 m) + Fin.append (0 : Config 2 k) u : Config 2 (k+m)) i
  cases i using Fin.addCases <;> simp

theorem append_analytic (x : Config 2 k) (y : Config 2 m) :
    AnalyticAt ℝ (fun v : Config 2 m => (Fin.append x v : Config 2 (k+m))) y := by
  rw [append_eq]
  exact analyticAt_const.add ((appendLinear k m).analyticAt _)

theorem derivatives_append {F : Config 2 (k+m) → ℝ} {x : Config 2 k}
    (hF : AnalyticAt ℝ F (Fin.append x y)) (I : List (Fin m × Fin 3)) :
    derivatives I (fun v => F (Fin.append x v)) y =
      derivatives (skip k I) F (Fin.append x y) := by
  induction I generalizing y with
  | nil => rfl
  | cons p I ih =>
    have he : derivatives I (fun v => F (Fin.append x v)) =ᶠ[𝓝 y]
        (derivatives (skip k I) F ∘ fun v => Fin.append x v) :=
      ((append_analytic x y).continuousAt.eventually hF.eventually_analyticAt).mono
        fun _ hv => ih hv
    have hc : HasFDerivAt (fun v : Config 2 m => (Fin.append x v : Config 2 (k+m)))
        (appendLinear k m) y := by
      rw [append_eq]
      exact (appendLinear k m).hasFDerivAt.const_add _
    have ht : appendLinear k m (Pi.single p.1 (Pi.single p.2 1)) =
        Pi.single (Fin.natAdd k p.1) (Pi.single p.2 1) := by
      funext i
      change (Fin.append (0 : Config 2 k) (Pi.single p.1 (Pi.single p.2 1) : Config 2 m) :
        Config 2 (k+m)) i = _
      cases i using Fin.addCases <;> simp [Pi.single_apply]
      rename_i j
      intro h
      have he : j.val = k + p.1.val := congrArg Fin.val h
      omega
    change fderiv ℝ (derivatives I (fun v => F (Fin.append x v))) y
        (Pi.single p.1 (Pi.single p.2 1)) =
      fderiv ℝ (derivatives (skip k I) F) (Fin.append x y)
        (Pi.single (Fin.natAdd k p.1) (Pi.single p.2 1))
    have hg := (analytic_derivatives hF (skip k I)).differentiableAt.hasFDerivAt
    rw [he.fderiv_eq, (hg.comp y hc).fderiv, ContinuousLinearMap.comp_apply, ht]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active
end
