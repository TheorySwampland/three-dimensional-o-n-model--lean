module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Matching
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Charge exchange pays one signed row for each positive label.
Negative labels are removed by index, even if their sites coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.Dipole NonGaussian.Bridge.Arm
open Collision (State)
open Thermal Thermal.Infrared.Replica.Matching

variable {ν : State} {I : Type} [Fintype I]

private theorem sum_bound (hν : Length.Return.Active ν) (q : I → Bool) (x : I → Site)
    {b : I → ℝ} (hb : ∀ i, 0 ≤ b i) {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ i, (∑ j, if q i = q j then 0 else b i*b j*twoPoint ν (x i-x j)) ≤ C)
    (P N : List I) (hn : N.Nodup) (hs : ∀ i ∈ P, ∀ j ∈ N, q i ≠ q j) :
    (P.map b).prod * (N.map b).prod * corr ν (labels (P.map x) / labels (N.map x)) ≤
      C ^ P.length := by
  classical
  have hw (W : List I) : 0 ≤ (W.map b).prod := by
    apply List.prod_nonneg
    intro u hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    exact hb i
  have hc : 0 ≤ C := zero_le_one.trans hC
  induction P generalizing N with
  | nil =>
    cases N with
    | nil => simp
    | cons j N =>
      have hv := hν.corr_leg (labels ((j::N).map x)) 1 (x j) (N.map x) [] (by
        rw [div_one, List.map_cons,labels_cons,labels_nil,div_one])
      rw [corr_one,mul_one,legSum_nil] at hv
      simp only [List.map_nil,labels_nil,one_div,corr_inv,List.length_nil,pow_zero]
      exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw []) (hw _)) hv).trans zero_le_one
  | cons i P ih =>
    let p := labels ((i::P).map x) / labels (N.map x)
    have hx := hν.corr_leg p 1 (x i) (P.map x) (N.map x) (div_one _)
    rw [corr_one,mul_one,legSum_map] at hx
    have ht := mul_le_mul_of_nonneg_left hx (mul_nonneg (hw (i::P)) (hw N))
    rw [← legSum_mul] at ht
    let row := fun j => if q i = q j then 0 else b i*b j*twoPoint ν (x i-x j)
    refine ht.trans ((legSum_mono (L := N) (g := fun j => row j * C ^ P.length) ?_).trans ?_)
    · intro j hj
      have hg := ih (N.erase j) (hn.erase j)
        (fun k hk l hl => hs k (List.mem_cons_of_mem _ hk) l (List.erase_subset hl))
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
      have hp : 0 ≤ b i*b j*twoPoint ν (x i-x j) :=
        mul_nonneg (mul_nonneg (hb i) (hb j)) (hν.twoPoint_nonneg _)
      rw [hf,one_mul,hν.corr_dipole, List.map_cons,List.prod_cons,← List.prod_map_erase b hj,
        show row j = b i*b j*twoPoint ν (x i-x j) from ite_eq_right (hs i List.mem_cons_self j hj)]
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hg hp)
    rw [legSum,← List.sum_toFinset _ hn,← Finset.sum_mul,List.length_cons,pow_succ']
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (h i)) (pow_nonneg hc _)
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => ?_
    unfold row
    split
    · exact le_rfl
    exact mul_nonneg (mul_nonneg (hb i) (hb j)) (hν.twoPoint_nonneg _)

theorem lattice (hν : Length.Return.Active ν) (q : I → Bool) (x : I → Site)
    {b : I → ℝ} (hb : ∀ i, 0 ≤ b i) {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ i, (∑ j, if q i = q j then 0 else b i*b j*twoPoint ν (x i-x j)) ≤ C) :
    (∏ i, b i) * corr ν (charge q x) ≤ C ^ Fintype.card I := by
  classical
  let P := Finset.univ.filter fun i => q i = true
  let N := Finset.univ.filter fun i => ¬q i = true
  have he : charge q x = labels (P.toList.map x) / labels (N.toList.map x) := by
    simp only [charge,P,N,Finset.prod_ite,labels,List.map_map,Finset.prod_map_toList,
      Function.comp_def,div_eq_mul_inv,Finset.prod_inv_distrib]
  have hl : P.toList.length + N.toList.length = Fintype.card I := by
    rw [Finset.length_toList,Finset.length_toList]
    exact Finset.card_filter_add_card_filter_not ..
  have hg := sum_bound hν q x hb hC h P.toList N.toList N.nodup_toList (by
    intro i hi j hj
    have h₁ := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
    have h₂ := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
    exact fun eq => h₂ (eq.symm.trans h₁))
  have hp : (P.toList.map b).prod * (N.toList.map b).prod = ∏ i, b i := by
    rw [Finset.prod_map_toList,Finset.prod_map_toList]
    exact Finset.prod_filter_mul_prod_filter_not ..
  rw [← he,hp] at hg
  exact hg.trans (pow_le_pow_right₀ hC (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
