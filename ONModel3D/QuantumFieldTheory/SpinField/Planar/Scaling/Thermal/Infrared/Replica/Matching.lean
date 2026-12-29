module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Matching.Definition
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Matching

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.Dipole NonGaussian.Bridge.Arm
open Collision (State)

variable {ν : State} {I : Type} [Fintype I]

omit [Fintype I] in
private theorem list_bound (hν : Length.Return.Active ν) (x : I → Site)
    {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) {z : ℝ} (hz : 0 ≤ z)
    (P N : List I)
    (h : ∀ i ∈ P, ∀ j ∈ N, z*z*twoPoint ν (x i-x j) ≤ a i*a j) :
    z^(P.length+N.length) * corr ν (labels (P.map x) / labels (N.map x)) ≤
      ((P.length+N.length).factorial:ℝ) * ((P.map a).prod * (N.map a).prod) := by
  classical
  have hw (W : List I) : 0 ≤ (W.map a).prod := by
    apply List.prod_nonneg
    intro u hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    exact ha i
  induction P generalizing N with
  | nil =>
    cases N with
    | nil => simp
    | cons j N =>
      have hv := hν.corr_leg (labels ((j::N).map x)) 1 (x j) (N.map x) [] (by
        rw [div_one, List.map_cons,labels_cons,labels_nil,div_one])
      rw [corr_one,mul_one,legSum_nil] at hv
      rw [List.map_nil,labels_nil,one_div,corr_inv]
      exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hz _) hv).trans
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hw []) (hw _)))
  | cons i P ih =>
    let k := P.length + N.length
    let p := labels ((i::P).map x) / labels (N.map x)
    have hx := hν.corr_leg p 1 (x i) (P.map x) (N.map x) (div_one _)
    rw [corr_one,mul_one,legSum_map] at hx
    let A := ((i::P).map a).prod * (N.map a).prod
    have hA : 0 ≤ A := mul_nonneg (hw _) (hw _)
    have ht : z^((i::P).length + N.length) * corr ν p ≤ _ :=
      mul_le_mul_of_nonneg_left hx (pow_nonneg hz _)
    rw [← legSum_mul] at ht
    refine ht.trans ((legSum_mono (L := N) (g := fun _ => k.factorial * A) ?_).trans ?_)
    · intro j hj
      have hg := ih (N.erase j)
        (fun b hb c hc => h b (List.mem_cons_of_mem _ hb) c (List.erase_subset hc))
      have he : labels (N.map x) = XY.evaluation (x j) * labels ((N.erase j).map x) := by
        simpa only [labels,List.map_map,Function.comp_def] using
          (List.prod_map_erase (fun v => XY.evaluation (x v)) hj).symm
      have hf : p * XY.evaluation (x j) / XY.evaluation (x i) =
          labels (P.map x) / labels ((N.erase j).map x) := by
        unfold p
        rw [List.map_cons,labels_cons,he]
        apply Additive.ofMul.injective
        simp only [ofMul_mul,ofMul_div]
        abel
      have hl : P.length + (N.erase j).length + 2 = (i::P).length + N.length := by
        rw [List.length_erase_of_mem hj,List.length_cons]
        have := List.length_pos_of_mem hj
        omega
      have hm : P.length + (N.erase j).length ≤ k := by
        rw [List.length_erase_of_mem hj]
        unfold k
        omega
      have hc := hg.trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.factorial_le hm)) (mul_nonneg (hw P) (hw _)))
      rw [hf,one_mul,hν.corr_dipole,← hl,pow_add]
      refine (le_of_eq ?_).trans ((mul_le_mul (h i List.mem_cons_self j hj) hc
        (mul_nonneg (pow_nonneg hz _) (hν.corr_nonneg _)) (mul_nonneg (ha i) (ha j))).trans_eq ?_)
      · ring
      rw [show A = a i * (P.map a).prod * (a j * ((N.erase j).map a).prod) by
        unfold A
        rw [List.map_cons,List.prod_cons,List.prod_map_erase a hj]]
      ring
    rw [legSum_const,List.length_cons,show P.length + 1 + N.length = k+1 by unfold k;omega,
      Nat.factorial_succ,Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)) hA

theorem bound (hν : Length.Return.Active ν) (q : I → Bool) (x : I → Site)
    {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) {z : ℝ} (hz : 0 ≤ z)
    (h : ∀ i j, q i ≠ q j → z*z*twoPoint ν (x i-x j) ≤ a i*a j) :
    z^(Fintype.card I) * corr ν (charge q x) ≤
      ((Fintype.card I).factorial : ℝ) * ∏ i, a i := by
  classical
  let P := Finset.univ.filter fun i => q i = true
  let N := Finset.univ.filter fun i => ¬q i = true
  have he : charge q x = labels (P.toList.map x) / labels (N.toList.map x) := by
    simp only [charge,P,N,Finset.prod_ite,labels,List.map_map,Finset.prod_map_toList,
      Function.comp_def,div_eq_mul_inv,Finset.prod_inv_distrib]
  have hl : P.toList.length + N.toList.length = Fintype.card I := by
    rw [Finset.length_toList,Finset.length_toList]
    exact Finset.card_filter_add_card_filter_not ..
  have hg := list_bound hν x ha hz P.toList N.toList (fun i hi j hj => h i j (by
    have h₁ := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
    have h₂ := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
    exact fun eq => h₂ (eq.symm.trans h₁)))
  have hp : (P.toList.map a).prod * (N.toList.map a).prod = ∏ i, a i := by
    rw [Finset.prod_map_toList,Finset.prod_map_toList]
    exact Finset.prod_filter_mul_prod_filter_not ..
  rw [hl,← he,hp] at hg
  exact hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Matching
end
