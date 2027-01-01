module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent.Shell

/-! Identify the fine base law and both private readouts on the translated physical carrier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent

open Critical Reference Finset WordJet
open Recovery.Layer.Band.Tree (combine extent power extra extract)
open Recovery.Letter (Word)
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Meet.Separation (Outside transition)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Magnetic.Word.Survey (Sheet ring circle position)
open Magnetic.Word.Cross (Place Full Push)
open Magnetic.Word.Random (Kernel)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m t H N D : ℕ}
    {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    {u : Site} {S : Finset Site} (a : inputs K (ring u H) t ⊆ S)
    (hS : S ⊆ box (2*D)) (P : Place D H N (extent m t)) (hH : H ≤ N)
    (b : Law A)

local notation "Ω" => Full A A (extent m t) H N
local notation "R" => power (Meet.Terminal.rule hc) t
local notation "E" => Equiv.trans (Ring.divide A (Nat.div_le_self H 2))
  (Equiv.prodCongr (Equiv.refl _) (Equiv.symm (position (A := A) u H)))

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
local notation "Q" => Cross.actual (Ring.hide b (H/2) R) q.toMeasure hH
local notation "Y" => noisy (Cross.auxiliary b H) (shell a)

theorem gate (hq : Homogeneous q) (hz : P.z = width (extent m t) • u) :
    Gate Q P.view (fun x => E x.1) q hS Y := by
  have hi := Cross.original_push P R hq hH
  intro g
  let W := fun v : Sheet D A => ∑ o, (Y).mass (crop hS v) o * g (v,o)
  have ht := hi W
  rw [Fintype.sum_prod_type,sum_comm]
  refine Eq.trans ?_ (ht.trans ?_)
  · refine sum_congr rfl fun w _ => ?_
    rw [show W (P.portion w) = _ from (Equiv.sum_comp E
      (fun z => (Y).mass (crop hS (P.portion w)) z * g (P.portion w,z))).symm]
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [Cross.actual,row hc a hS P hH b hz,mul_assoc]
    rfl
  rw [Fintype.sum_prod_type]
  simp only [Kernel.law,Kernel.along,Function.comp_apply,W,mul_sum,mul_assoc]

variable (F : Kernel (↥S → A) I) (G : Kernel (↥S → A) J)

def side (F : Kernel (↥S → A) I) : Kernel (Full A A (extent m t) H N) I :=
  F.along (crop hS ∘ P.view)

theorem joint (hq : Homogeneous q) (hz : P.z = width (extent m t) • u) :
    Joint (((side hS P F).pair (side hS P G)).law Q) (P.view ∘ Prod.fst)
      (fun x => E x.1.1) (fun x => x.2.1) (fun x => x.2.2) q hS Y
      (F.along Prod.fst) (G.along Prod.fst) :=
  (gate hc a hS P hH b hq hz).add _ (fun _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent
end
