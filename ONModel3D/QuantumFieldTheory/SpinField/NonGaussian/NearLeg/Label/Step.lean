module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label.Outputs
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
import Mathlib.Tactic.Abel

/-! Pointwise specialization of the labelled auxiliary exchange. No
ordinary end is averaged, in particular the remote end is kept once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label

open MeasureTheory StatisticalMechanics.PhaseDiagram Bridge.Arm Dipole
open Dipole.Label (atSites cut leg_cut cut_congr label_remove labels_append doubles site_exchange)
open XY (evaluation)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

def value (ν : ProbabilityMeasure (SpinConfiguration 2)) (X Y P N : List Site) :=
  atSites ν (doubles X Y) P N

def pad (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : Site → Site)
    (x : Site) (Y : List Site) := atSites ν (evaluation x / labels Y) (Y.map f) [f x]

local macro "regroup" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_div,ofMul_mul,ofMul_pow,ofMul_one,ofMul_inv]
             abel))

theorem flip (ν : ProbabilityMeasure (SpinConfiguration 2)) (X Y P N : List Site) :
    value ν X Y P N = value ν Y X N P := by
  unfold value atSites doubles
  rw [← corr_inv]
  congr 1
  regroup

theorem transfer (hν : IsFreeBoundaryState betaChi ν) (f : Site → Site) (x : Site)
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

def price (w : Site → ℝ) (P : List Site) : ℝ := (P.map w).prod

@[simp] theorem price_cons (w : Site → ℝ) (x : Site) (P : List Site) :
    price w (x::P) = w x * price w P := rfl

@[simp] theorem price_nil (w : Site → ℝ) : price w [] = 1 := rfl

theorem price_remove {N Q : List Site} {b : Site} (w : Site → ℝ) (hp : N.Perm (b::Q)) :
    price w N = w b * price w Q := (hp.map w).prod_eq

theorem price_nonneg {w : Site → ℝ} (hw : ∀ x, 0 ≤ w x) (P : List Site) :
    0 ≤ price w P := List.prod_nonneg fun _ h => by
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      exact hw x

theorem ordinary (hν : IsFreeBoundaryState betaChi ν) {w : Site → ℝ}
    (P N : List Site) (hl : P.length = N.length)
    (hp : ∀ x ∈ P, ∀ y ∈ N, twoPoint ν (x-y) ≤ w x * w y) :
    corr ν (labels P / labels N) ≤ N.length.factorial * price w P * price w N := by
  induction P generalizing N with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp hl.symm
    simp
  | cons x P ih =>
    let p := labels (x::P) / labels N
    have hh := corr_leg hν p 1 x P N (div_one _)
    rw [corr_one,mul_one,leg_cut] at hh
    refine hh.trans ((Dipole.Label.cut_bound (C :=
      P.length.factorial * price w (x::P) * price w N) ?_).trans_eq ?_)
    · intro y Q hy
      have hn := hy.length_eq
      rw [List.length_cons] at hl hn
      have he : p * evaluation y / evaluation x = labels P / labels Q := by
        simp only [p,labels_cons,label_remove hy]
        regroup
      rw [he,one_mul,corr_dipole hν]
      have hf := ih Q (by omega) (fun a ha b hb =>
        hp a (List.mem_cons_of_mem _ ha) b (hy.mem_iff.mpr (List.mem_cons_of_mem _ hb)))
      refine (mul_le_mul hf (hp x List.mem_cons_self y (hy.mem_iff.mpr List.mem_cons_self))
        (Threshold.twoPoint_nonneg hν _) ((corr_nonneg hν _).trans hf)).trans_eq ?_
      rw [price_remove w hy,price_cons,show Q.length = P.length by omega]
      ring
    · rw [← hl,List.length_cons,Nat.factorial_succ,Nat.cast_mul]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label
end
