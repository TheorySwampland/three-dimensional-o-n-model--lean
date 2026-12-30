module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Record.Stage

/-! Factor a complete prefix into its active mixed marginal and
the private outputs already fixed by their fine inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Filter Finset Reference
open UniqueCFT.Report (Law)
open Carrier.Balance
open Real (log)
open scoped Classical Topology

namespace History

variable {X Y F C U A : Type} {V : Finset Site}



private theorem select (S : Finset Site) (x : ↥V → F × U) (w : ↥V → F) (z : ↥V → U) :
    (first F U).agree S (weave w z) x ↔
      z = Prod.snd ∘ x ∧ ∀ i : ↥V, i.val ∈ S → w i = (x i).1 := by
  exact ⟨fun h => ⟨funext fun i => (h i).1,fun i => (h i).2⟩,
    fun h i => ⟨congrFun h.1 i,h.2 i⟩⟩

variable [Fintype U]

theorem selected (K : F → Law U) (S : Finset Site)
    (x : ↥V → F × U) (w : ↥V → F) :
    (batch K w).mean (fun z => if (first F U).agree S (weave w z) x then 1 else 0) =
      if ∀ i : ↥V, i.val ∈ S → w i = (x i).1 then (batch K w).mass (Prod.snd ∘ x) else 0 := by
  simp only [Law.mean]
  rw [sum_eq_single_of_mem (Prod.snd ∘ x) (mem_univ _)]
  · by_cases h : ∀ i : ↥V, i.val ∈ S → w i = (x i).1
    · rw [ite_eq_left ((select ..).mpr ⟨rfl,h⟩),mul_one,ite_eq_left h]
    rw [ite_eq_right (fun e => h ((select ..).mp e).2),mul_zero,ite_eq_right h]
  intro z _ hz
  rw [ite_eq_right (fun e => hz ((select ..).mp e).1),mul_zero]

def privateProb (K : F → Law U) (x : ↥V → F × U) (S : Finset Site) :=
  ∏ i : ↥V, if i.val ∈ S then (K (x i).1).mass (x i).2 else 1

theorem private_pos (K : F → Law U) (x : ↥V → F × U) (S : Finset Site) :
    0 < privateProb K x S := by
  apply prod_pos
  intro i _
  split
  · exact (K _).positive _
  exact one_pos

variable [Fintype F]

theorem mask (p : Law (↥V → F)) (K : F → Law U) (x : ↥V → F × U) (S : Finset Site) :
    (first F U).prob (tape p K) x S =
      mixedMass p K (Prod.fst ∘ x) (Prod.snd ∘ x) S * privateProb K x S := by
  rw [Stage.prob,tape_mean,mixedMass]
  unfold Law.mean
  rw [sum_mul]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_assoc]
  refine congrArg (p.mass w * ·) ((selected K S x w).trans ?_)
  rw [privateProb,← prod_mul_distrib]
  simp only [Function.comp_apply]
  split
  next h =>
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i.val ∈ S
    · simp only [ite_eq_left hi,h i hi,ite_true,one_mul,Function.comp_apply]
    simp only [ite_eq_right hi,mul_one,Function.comp_apply]
  next h =>
    obtain ⟨i,hh⟩ := not_forall.mp h
    obtain ⟨hi,hx⟩ := Classical.not_imp.mp hh
    symm
    exact prod_eq_zero (mem_univ i) (by simp [hi,hx])

end History

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
