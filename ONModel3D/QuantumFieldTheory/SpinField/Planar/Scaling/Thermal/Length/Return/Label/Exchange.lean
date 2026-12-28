module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label.Step
import all ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Exchange
import Mathlib.Tactic.Abel

/-! Exchange using the actual homogeneous Gibbs coupling of the row.
The location of an ordinary label in one copy determines its charge
after transfer to the other copy. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label

open MeasureTheory StatisticalMechanics.PhaseDiagram NonGaussian Bridge.Arm Dipole
open Dipole.Label (atSites cut leg_cut cut_congr label_remove labels_append doubles cut_append)
open NearLeg.Label (value pad price price_cons price_remove)
open Collision (State)
open XY (evaluation)

variable {ν : State}

local macro "collect_ends" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_div,ofMul_mul]
             abel))

theorem site_exchange (hν : Active ν)
    (A B : XY.Charge Site) (x : Site) (X Y : List Site)
    (h : A / B = evaluation x * labels X / labels Y) (p n r t : List Site) :
    atSites ν A p n * atSites ν B r t ≤
      cut Y (fun w _ => atSites ν (A * evaluation w / evaluation x) p n *
        atSites ν (B * evaluation x / evaluation w) r t) +
      cut n (fun w q => atSites ν (A / evaluation x) p q *
        atSites ν (B * evaluation x) r (w::t)) +
      cut r (fun w q => atSites ν (A / evaluation x) (w::p) n *
        atSites ν (B * evaluation x) q t) := by
  let U := A * labels p / labels n
  let V := B * labels r / labels t
  have hd : U / V = evaluation x * labels (X++p++t) / labels (Y++n++r) := by
    simp only [labels_append]
    rw [show U / V = A/B * (labels p / labels n) / (labels r / labels t)
      by unfold U V; collect_ends, h]
    collect_ends
  refine (hν.corr_leg U V x _ _ hd).trans_eq ?_
  rw [cut_append, cut_append, leg_cut, leg_cut, leg_cut]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · apply cut_congr
    intro w q _
    unfold U V atSites
    congr 2 <;> collect_ends
  · apply cut_congr
    intro w q hw
    simp only [U,V,atSites,label_remove hw,labels_cons]
    congr 2 <;> collect_ends
  · apply cut_congr
    intro w q hw
    simp only [U,V,atSites,label_remove hw,labels_cons]
    congr 2 <;> collect_ends

local macro "regroup" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_div,ofMul_mul,ofMul_pow,ofMul_one,ofMul_inv]
             abel))

theorem transfer (hν : Active ν) (f : Site → Site) (x : Site)
    (X Y P N : List Site) :
    value ν (x::X) Y P N * pad ν f x Y ≤
      cut Y (fun y Z => value ν X Z (x::P) (y::N) *
        value ν [x] [y] (Y.map f) (f x::Z)) +
      cut N (fun b Q => value ν X Y (x::P) Q *
        value ν [x] [] (Y.map f) (b::f x::Y)) +
      cut (Y.map f) (fun b Q => value ν X Y (b::x::P) N *
        value ν [x] [] Q (f x::Y)) := by
  have he : doubles (x::X) Y / (evaluation x / labels Y) =
      evaluation x * labels (X++X) / labels Y := by
    simp only [doubles,labels_cons,labels_append]
    regroup
  refine (site_exchange hν _ _ x _ _ he P N (Y.map f) [f x]).trans_eq ?_
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (cut_congr ?_) (cut_congr ?_)) (cut_congr ?_)
  · intro y Z hy
    simp only [value,doubles,atSites,labels_cons,labels_nil,label_remove hy]
    congr 2 <;> regroup
  · intro b Q _
    simp only [value,doubles,atSites,labels_cons,labels_nil]
    congr 2 <;> regroup
  · intro b Q _
    simp only [value,doubles,atSites,labels_cons,labels_nil]
    congr 2 <;> regroup

theorem ordinary (hν : Active ν) {w : Site → ℝ}
    (P N : List Site) (hl : P.length = N.length)
    (hp : ∀ x ∈ P, ∀ y ∈ N, twoPoint ν (x-y) ≤ w x * w y) :
    corr ν (labels P / labels N) ≤ N.length.factorial * price w P * price w N := by
  induction P generalizing N with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp hl.symm
    simp
  | cons x P ih =>
    let p := labels (x::P) / labels N
    have hh := hν.corr_leg p 1 x P N (div_one _)
    rw [corr_one,mul_one,leg_cut] at hh
    refine hh.trans ((Dipole.Label.cut_bound (C :=
      P.length.factorial * price w (x::P) * price w N) ?_).trans_eq ?_)
    · intro y Q hy
      have hn := hy.length_eq
      rw [List.length_cons] at hl hn
      have he : p * evaluation y / evaluation x = labels P / labels Q := by
        simp only [p,labels_cons,label_remove hy]
        regroup
      rw [he,one_mul,hν.corr_dipole]
      have hf := ih Q (by omega) (fun a ha b hb =>
        hp a (List.mem_cons_of_mem _ ha) b (hy.mem_iff.mpr (List.mem_cons_of_mem _ hb)))
      refine (mul_le_mul hf (hp x List.mem_cons_self y (hy.mem_iff.mpr List.mem_cons_self))
        (hν.twoPoint_nonneg _) ((hν.corr_nonneg _).trans hf)).trans_eq ?_
      rw [price_remove w hy,price_cons,show Q.length = P.length by omega]
      ring
    · rw [← hl,List.length_cons,Nat.factorial_succ,Nat.cast_mul]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label
