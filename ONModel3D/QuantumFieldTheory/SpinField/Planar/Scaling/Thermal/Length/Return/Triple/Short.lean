module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Charge
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Result
import Mathlib.Tactic.Abel

/-! The short-distance case of large-charge/gaussmark.md (5). Remove
the other positive labels first. The last two negative partners are
then paired with the two reserved far labels, which may coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple

open Collision (State siteMoment siteMoment_re)
open StatisticalMechanics.PhaseDiagram
open Collision.Fusion Collision.Fusion.Estimate Collision.Fusion.Estimate.Triple

open NonGaussian Bridge.Arm
open StatisticalMechanics.PhaseDiagram.XY (evaluation)

variable {ν : State} {d D : ℝ}

private theorem siteMoment_nonneg (hν : Active ν) (p n : List Site) :
    0 ≤ (siteMoment ν p n).re := by
  rw [siteMoment_re]
  exact hν.corr_nonneg _

private theorem siteMoment_remove (hν : Active ν) (a : Site) (p n : List Site) :
    (siteMoment ν (a :: p) n).re ≤
      (n.map fun b => twoPoint ν (a - b) * (siteMoment ν p (n.erase b)).re).sum := by
  have h := hν.corr_leg (labels (a :: p) / labels n) 1 a p n (div_one _)
  rw [Dipole.corr_one, mul_one] at h
  rw [siteMoment_re]
  refine h.trans_eq (legSum_congr fun b hb => ?_)
  have he : labels n = XY.evaluation b * labels (n.erase b) :=
    (List.prod_map_erase XY.evaluation hb).symm
  have hr : labels (a :: p) / labels n * XY.evaluation b / XY.evaluation a =
      labels p / labels (n.erase b) := by
    rw [labels_cons, he]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  rw [hr, one_mul, hν.corr_dipole, siteMoment_re, mul_comm]
  rfl

private theorem reserve_pair (hν : Active ν) (x t : Site)
    (P N : List Site) (hl : N.length = P.length + 2) (hd : 0 ≤ d) (hD : 0 ≤ D)
    (hg : ∀ p ∈ P, ∀ s ∈ N, twoPoint ν (p-s) ≤ d)
    (hh : ∀ s ∈ N, ∀ q ∈ N, Bridge.fourPoint ν x t s q ≤ D) :
    (siteMoment ν (P ++ [x,t]) N).re ≤ (N.length.factorial : ℝ) * D * d ^ P.length := by
  induction P generalizing N with
  | nil =>
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hl
    have h := hh a (by simp) b (by simp)
    simp only [List.nil_append,siteMoment_re,labels_cons,labels_nil,mul_one]
    norm_num [Nat.factorial]
    exact h.trans (by linarith only [hD])
  | cons p P ih =>
    rw [List.cons_append]
    refine (siteMoment_remove hν p (P ++ [x,t]) N).trans ?_
    have hn : N.length = (P.length + 2) + 1 := by rw [List.length_cons] at hl; omega
    let C := d * (((P.length+2).factorial : ℝ) * D * d ^ P.length)
    refine le_trans (legSum_mono (L := N) (g := fun _ => C) ?_) ?_
    · intro r hr
      have hlen : (N.erase r).length = P.length + 2 := by
        rw [List.length_erase_of_mem hr,hn,Nat.add_sub_cancel]
      have hsub : N.erase r ⊆ N := List.erase_subset
      have h := ih (N.erase r) hlen
        (fun q hq s hs => hg q (List.mem_cons_of_mem _ hq) s (hsub hs))
        (fun q hq s hs => hh q (hsub hq) s (hsub hs))
      rw [hlen] at h
      exact mul_le_mul (hg p List.mem_cons_self r hr) h (siteMoment_nonneg hν _ _) hd
    · rw [legSum_const,hn,Nat.factorial_succ,Nat.cast_mul,List.length_cons,pow_succ]
      unfold C
      exact le_of_eq (by ring)

/-- Reserve x and t together, with ordinary pair costs for the other
positive labels. There is no assumption on distances or coincidences. -/
theorem partner_pair (hν : Active ν) (x t : Site)
    (P N : List Site) (hl : N.length = P.length + 2) (hd : 0 ≤ d) (hD : 0 ≤ D)
    (hg : ∀ p ∈ P, ∀ s ∈ N, twoPoint ν (p-s) ≤ d)
    (hh : ∀ s ∈ N, ∀ q ∈ N, Bridge.fourPoint ν x t s q ≤ D) :
    Dipole.corr ν (evaluation x * evaluation t * labels P / labels N) ≤
      (N.length.factorial : ℝ) * D * d ^ P.length := by
  have h := reserve_pair hν x t P N hl hd hD hg hh
  have he : labels (P ++ [x,t]) = evaluation x * evaluation t * labels P := by
    simp only [labels,List.map_append,List.prod_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one]
    exact mul_comm _ _
  rw [siteMoment_re,he] at h
  exact h

/-- Reserve both copies of x, with ordinary pair costs for all other
positive labels. There is no assumption on distances or coincidences. -/
theorem partner (hν : Active ν) (x : Site)
    (P N : List Site) (hl : N.length = P.length + 2) (hd : 0 ≤ d) (hD : 0 ≤ D)
    (hg : ∀ p ∈ P, ∀ t ∈ N, twoPoint ν (p-t) ≤ d)
    (hh : ∀ t ∈ N, ∀ q ∈ N, H ν x t q ≤ D) :
    Dipole.corr ν (evaluation x ^ 2 * labels P / labels N) ≤
      (N.length.factorial : ℝ) * D * d ^ P.length := by
  rw [sq]
  exact partner_pair hν x x P N hl hd hD hg hh

theorem short (hν : Active ν) (x u v y z w : Site) (D : ℝ) (hD : 0 ≤ D)
    (hh : ∀ t ∈ [w,y,u], ∀ q ∈ [w,y,u], H ν x t q ≤ D) :
    triple ν x u v y z w ≤ 120 * D := by
  have hs : [w,w,y,y,u] ⊆ [w,y,u] := by simp
  have h := partner hν x [z,z,v] [w,w,y,y,u] rfl zero_le_one hD
    (fun p _ t _ => (hν.corr_dipole p t) ▸ Dipole.corr_le_one ν _)
    (fun t ht q hq => hh t (hs ht) q (hs hq))
  have he : word x u v y z w = evaluation x ^ 2 * labels [z,z,v] / labels [w,w,y,y,u] := by
    simp only [word,labels_cons,labels_nil,mul_one]
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul,ofMul_pow]
    abel
  change Dipole.corr ν (word x u v y z w) ≤ _
  rw [he]
  rw [show ([w,w,y,y,u].length.factorial : ℝ) = 120 by norm_num [Nat.factorial],
    one_pow,mul_one] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple
