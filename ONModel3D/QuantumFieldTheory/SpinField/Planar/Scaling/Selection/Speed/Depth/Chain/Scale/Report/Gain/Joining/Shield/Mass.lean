module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Log
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Tape

/-! The likelihood of a partially revealed word under
the joint tape is exactly the restricted mass used by the scheduled
disclosure, including on nonrectangular regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield

open Finset MeasureTheory Reference StatisticalMechanics
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Tier (Route)
open Real (exp log)
open scoped Classical

variable {F C A Y Z : Type} {V U W I S : Finset Site} {i : Site}
    {m n N : ℕ} {d D κ : ℝ}

open Carrier.Balance (tape tape_mean restrictedMass weave batch)

private def equal (x y : A) : ℝ := if x = y then 1 else 0

private theorem equal_mean {X : Type} [Fintype X] (p : Law X) (f : X → A) (y : A) :
    Trace.mass univ p.mass f y = p.mean (fun x => equal (f x) y) := by
  simp only [Trace.mass,sum_filter,Law.mean,equal,mul_ite,mul_one,mul_zero]

private theorem equal_product {X : Type} [Fintype X] (x y : X → A) :
    equal x y = ∏ j, equal (x j) (y j) := by
  by_cases h : x = y
  · subst x
    simp [equal]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  rw [equal,ite_eq_right h]
  exact (prod_eq_zero (mem_univ j) (show equal (x j) (y j) = 0 from ite_eq_right hj)).symm

variable [Fintype F] [Fintype C]

omit [Fintype F] in
private theorem single (p : Law C) (j : Site) (t : F) (x : F × C) (W S : Finset Site) :
    p.mean (fun c => equal
      (if j ∈ W then some (select S j (t,c)) else none)
      (if j ∈ W then some (select S j x) else none)) =
    if j ∈ W then (if j ∈ S then (if t = x.1 then 1 else 0) else p.mass x.2) else 1 := by
  by_cases hj : j ∈ W
  · by_cases hs : j ∈ S
    · simp [equal,select,hj,hs]
    simp [equal,select,hj,hs,Law.mean,mul_ite]
  simp [equal,hj]

theorem mask_mass (p : Law (Trace.Pattern F V)) (K : F → Law C)
    (W S : Finset Site) (x : Trace.Pattern (F × C) V) :
    Trace.mass univ (tape p K).mass (mask W S) (mask W S x) =
      restrictedMass p K (Prod.fst ∘ x) (Prod.snd ∘ x) W S := by
  rw [equal_mean,tape_mean,restrictedMass]
  refine congrArg p.mean (funext fun w => ?_)
  let f (j : ↥V) (c : C) := equal
    (if j.val ∈ W then some (select S j.val (w j,c)) else none)
    (if j.val ∈ W then some (select S j.val (x j)) else none)
  have he (z : Trace.Pattern C V) :
      equal (mask W S (weave w z)) (mask W S x) = ∏ j, f j (z j) :=
    equal_product _ _
  simp_rw [he]
  rw [batch,Law.array_factor,prod_filter]
  exact prod_congr rfl fun j _ => single (K (w j)) j.val (w j) (x j) W S

theorem joint_mass {X : Type} [Fintype X] (p : Law X)
    (f : X → Y) (g : X → Z) (h : ∀ x y, f x = f y ↔ g x = g y) (x : X) :
    Trace.mass univ p.mass f (f x) = Trace.mass univ p.mass g (g x) :=
  le_antisymm (key_mono p f g _ _ fun y => (h y x).mp)
    (key_mono p g f _ _ fun y => (h y x).mpr)

theorem section_mass (p : Law (Trace.Pattern (F × C) V)) (hi : I ⊆ W)
    (S : Finset Site) (x : Trace.Pattern (F × C) V) :
    Trace.mass univ p.mass (Trace.joint (mask (W \ I) S) (mask I S))
      (mask (W \ I) S x,mask I S x) =
    Trace.mass univ p.mass (mask W S) (mask W S x) :=
  joint_mass p _ _ (fun _ _ => joint_eq hi) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield
end
