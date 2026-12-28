module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Append

/-!
# Moving a pair of magnetic entries past a fixed prefix

The same permutation is used for labels and positions. The right
block contains the external magnetic points.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

variable {k m : ℕ}

def across (k m : ℕ) : Equiv.Perm (Fin (k+(m+2))) where
  toFun := Fin.append (fun i : Fin k => (Fin.castAdd m i).succ.succ)
    (Fin.cons 0 (Fin.cons 1 (fun i : Fin m => (Fin.natAdd k i).succ.succ)))
  invFun := Fin.cons (Fin.natAdd k (0 : Fin (m+2)))
    (Fin.cons (Fin.natAdd k (1 : Fin (m+2)))
      (Fin.append (fun i : Fin k => Fin.castAdd (m+2) i)
        (fun i : Fin m => Fin.natAdd k i.succ.succ)))
  left_inv i := by
    cases i using Fin.addCases with
    | left i => simp
    | right i =>
      cases i using Fin.cases with
      | zero => simp
      | succ i => cases i using Fin.cases <;> simp
  right_inv i := by
    change Fin (k+m+2) at i
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      cases i using Fin.cases with
      | zero => simp
      | succ i => cases i using Fin.addCases <;> simp

theorem across_apply {α : Type*} (x : Fin k → α) (a b : α) (y : Fin m → α) :
    (Fin.cons a (Fin.cons b (Fin.append x y)) : Fin (k+m+2) → α) ∘ across k m =
      Fin.append x (Fin.cons a (Fin.cons b y)) := by
  funext i
  change Fin (k+(m+2)) at i
  cases i using Fin.addCases with
  | left i => simp [across]
  | right i =>
    cases i using Fin.cases with
    | zero => simp [across]
    | succ i => cases i using Fin.cases <;> simp [across]

open Compact.Active (appendLinear append_eq append_analytic)

theorem prefix_single (k : ℕ) (i : Fin m) (u : Point 2) :
    appendLinear k m (Pi.single i u) = Pi.single (Fin.natAdd k i) u := by
  funext j
  change (Fin.append (0 : Config 2 k) (Pi.single i u : Config 2 m) : Config 2 (k+m)) j = _
  cases j using Fin.addCases <;> simp [Pi.single_apply]
  rename_i j
  intro h
  have he : j.val = k + i.val := congrArg Fin.val h
  omega

theorem prefix_leg {H : Config 2 (k+m) → ℝ} {x : Config 2 k} {y : Config 2 m}
    (h : AnalyticAt ℝ H (Fin.append x y)) (Δ : ℝ) (i : Fin m) (a : Fin 3) :
    legAction Δ (fun z => H (Fin.append x z)) y i a =
      legAction Δ H (Fin.append x y) (Fin.natAdd k i) a := by
  have hc : HasFDerivAt (fun v : Config 2 m => (Fin.append x v : Config 2 (k+m)))
      (appendLinear k m) y := by
    rw [append_eq]
    exact (appendLinear k m).hasFDerivAt.const_add _
  have ht : HasFDerivAt (fun z => H (Fin.append x z))
      ((fderiv ℝ H (Fin.append x y)).comp (appendLinear k m)) y :=
    h.differentiableAt.hasFDerivAt.comp y hc
  simp only [legAction, ht.fderiv, ContinuousLinearMap.comp_apply, prefix_single,
    Fin.append_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
