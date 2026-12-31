module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Array

/-! For one new disclosure only the chosen site's missing fine
letter is needed. The unused letters can be filled by a common
default without changing any earlier grade. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Carrier.Tier (pairLaw)
open Carrier.Balance (attach attach_mean extendBy)
open UniqueCFT.Report (Law)
open scoped Classical

namespace Lottery

variable {F C E : Type} [Fintype F] [Fintype C] [Fintype E]
    [Nonempty F] [Nonempty C] (p : Law F) (K : F → Law C) (J : C → Law E)
open Experiment (Independent)
open Carrier.Balance (Image)
variable {I : Type} [Fintype I] [DecidableEq I]
    (P : I → Law F) (d : I → Bool)

omit [Nonempty F] in
theorem coordinate (i : I) (f : F → ℝ) :
    (Law.array P).mean (fun x => f (x i)) = (P i).mean f := by
  let g (j : I) (x : F) := if j = i then f x else 1
  have hc := Law.array_factor P g
  have he (x : I → F) : (∏ j, g j (x j)) = f (x i) := by simp [g]
  have hh (j : I) : (P j).mean (g j) = if j = i then (P i).mean f else 1 := by
    by_cases hj : j = i
    · simp [g,hj]
    simp [g,hj]
  simpa only [he,hh,prod_ite_eq',mem_univ,ite_true] using hc

def same (d : I → Bool) (x y : I → F × C × E) : Prop :=
  ∀ i, (x i).2 = (y i).2 ∧ (d i → (x i).1 = (y i).1)

omit [Fintype I] [DecidableEq I] [Fintype F] [Fintype C] [Fintype E]
    [Nonempty F] [Nonempty C] in
theorem stable (x : I → F × C) (y : I → C × E) (z z' : I → F) :
    same d (merge d (x,y,z)) (merge d (x,y,z')) := by
  intro i
  cases he : d i <;> simp [merge,complete,he]

omit [Fintype I] [DecidableEq I] [Fintype F] [Fintype C] [Fintype E]
    [Nonempty F] [Nonempty C] in
theorem central (x : I → F × C) (y : I → C × E) (z z' : I → F)
    (i : I) (hz : z i = z' i) :
    (merge d (x,y,z) i).1 = (merge d (x,y,z') i).1 := by
  simp only [merge,hz]

theorem one (i : I) (f : (I → F × C × E) → ℝ)
    (hf : ∀ x y, same d x y → (x i).1 = (y i).1 → f x = f y) :
    (mixed K P d).mean (fun x => (extra K J d x).mean fun y =>
      ((P i).posterior K (x i).2).mean fun z => f (merge d (x,y,fun _ => z))) =
      (full K J P).mean f := by
  rw [← array_mean]
  refine congrArg _ (funext fun x => congrArg _ (funext fun y => ?_))
  rw [← coordinate (fun j => (P j).posterior K (x j).2) i
    (fun z => f (merge d (x,y,fun _ => z)))]
  exact congrArg (missing K P x).mean (funext fun z =>
    hf _ _ (stable _ _ _ _ _) (central _ _ _ _ _ _ rfl))

end Lottery

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
