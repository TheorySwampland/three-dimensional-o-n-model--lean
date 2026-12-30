module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Advance
import Mathlib.Tactic.Ring

/-! The outgoing private change of a report is the exact derivative of
its rule. Letters outside the cell of the channel do not contribute,
because a private change has total mass zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset
open Critical Meet Reference
open Recovery.Layer.Band.Tree (one combine child)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Gain.Private (differential)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

/-- One slot of a product derivative, with the old letter summed out. -/
theorem slot_sum {I B : Type} [Fintype I] [Fintype B] (p : I → Law B) (v : B → ℝ)
    (f : (I → B) → ℝ) (i : I) {S : Finset (I → B)} (hS : ∀ y, y ∈ S)
    {E : Finset I} (hE : ∀ j, j ∈ E ↔ j ≠ i) :
    ∑ y ∈ S, ((∏ j ∈ E, (p j).mass (y j))*v (y i))*f y =
      ∑ a, v a*(Law.array p).mean fun y => f (Function.update y i a) := by
  obtain rfl : S = univ := eq_univ_of_forall hS
  obtain rfl : E = univ.erase i := Finset.ext fun j => (hE j).trans (by simp)
  let swap (z : B × (I → B)) := (z.2 i,Function.update z.2 i z.1)
  let e := Function.Involutive.toPerm swap (by
    intro z
    simp only [swap,Function.update_self,Function.update_idem,Function.update_eq_self])
  let F (z : B × (I → B)) := v z.1*((∏ j, (p j).mass (z.2 j))*f (Function.update z.2 i z.1))
  symm
  simp only [Law.mean,Law.array,mul_sum]
  rw [← Fintype.sum_prod_type F]
  change (∑ z, F z) = _
  rw [← Equiv.sum_comp e F,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have hp (a : B) : (∏ j, (p j).mass ((Function.update y i a) j)) =
      (∏ j ∈ univ.erase i, (p j).mass (y j))*(p i).mass a := by
    rw [← prod_erase_mul _ _ (mem_univ i),Function.update_self]
    exact congrArg (·*(p i).mass a) (prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (ne_of_mem_erase hj)])
  change (∑ a, v (y i)*((∏ j, (p j).mass ((Function.update y i a) j))*
    f (Function.update (Function.update y i a) i (y i)))) = _
  simp only [Function.update_idem,Function.update_eq_self,hp]
  calc
    _ = (∑ a, (p i).mass a)*((∏ j ∈ univ.erase i, (p j).mass (y j))*v (y i)*f y) := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [Law.total,one_mul]

/-- A derivative in unread directions vanishes. -/
theorem differential_marginal {I J B : Type} [Fintype I] [Fintype J] [Fintype B] {c : J → I}
    (hc : Function.Injective c) (p : I → Law B) (v : I → B → ℝ) (hv : ∀ i, ∑ a, v i a = 0)
    (f : (J → B) → ℝ) {u : DecidableEq I} :
    differential p v (fun w => f (w ∘ c)) =
      ∑ j, ∑ a, v (c j) a*(Law.array fun j => p (c j)).mean fun y => f (Function.update y j a) := by
  obtain rfl : u = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  unfold Gain.Private.differential
  symm
  refine Fintype.sum_of_injective c hc _ _ (fun i hi => ?_) fun j => ?_
  · have h (w : I → B) (a : B) : Function.update w i a ∘ c = w ∘ c :=
      Function.update_comp_eq_of_notMem_range _ _ hi
    simp only [h,← sum_mul,hv,zero_mul]
  · refine sum_congr rfl fun a _ => congrArg (v (c j) a*·) ?_
    have h (w : I → B) : Function.update w (c j) a ∘ c = Function.update (w ∘ c) j a :=
      Function.update_comp_eq_of_injective _ hc _ _
    simp only [h]
    exact (marginal_sum hc p fun y => f (Function.update y j a)).symm

variable {B : Type} [Fintype B] {m ℓ : ℕ}

theorem outward_eq {K : Channel (width m) B} (hc : Mixing.Interior K)
    (P : Recovery.Letter.Sensor B 0 ℓ) {V : Ω → B → ℝ} (hV : ∀ σ, ∑ a, V σ a = 0) :
    outward (reader P) K (fun e => θ (width ℓ • e)) V =
      Gain.Private.output m (Terminal.rule hc) P V := by
  funext σ a
  have hinj : Function.Injective (Terminal.cell hc) := fun x y h =>
    Subtype.ext (congrArg (fun z : ↥(box m) => z.val) h)
  unfold Gain.Private.output
  refine Eq.trans ?_ (differential_marginal hinj (Recovery.Letter.Noise.laws P m 0 σ)
    (Gain.Private.rows ℓ m V σ) (fun i => hV _) fun y => (K.rule y).mass a).symm
  refine sum_congr rfl fun j _ => ?_
  refine (slot_sum (fun k : ↥K.cell => P.read σ k.val) (V (θ (width ℓ • j.val) σ))
    (fun y => (K.rule y).mass a) j (S := univ)
    (fun y => mem_univ y) fun k => ?_).trans (sum_congr rfl fun b _ => ?_)
  · simp
  · have h₁ : Gain.Private.rows ℓ m V σ (Terminal.cell hc j) b = V (θ (width ℓ • j.val) σ) b := by
      unfold Gain.Private.rows
      rw [Stress.Fixed.Construction.Mesh.Root.Block.center,zero_add]
      rfl
    have h₂ (k : ↥K.cell) : Recovery.Letter.Noise.laws P m 0 σ (Terminal.cell hc k) = P.read σ k.val := by
      unfold Recovery.Letter.Noise.laws child
      rw [smul_zero,zero_add]
      rfl
    rw [h₁]
    simp only [h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
