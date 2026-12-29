module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Wick
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! A finite positive majorant retaining the matching of signed legs.
Each recursion deletes its two endpoints before paying the next edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate


open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (twoPoint betaChi)
open NonGaussian.Dipole (corr)
open NonGaussian.Bridge.Arm
open Thermal.Infrared.Replica.Matching (charge)
open Angular.Lattice (gap gap_one)
namespace Response

variable {I : Type} {α C : ℝ}

section Pairing

variable [DecidableEq I]

def edges (α C : ℝ) : List I → List I → (I → Point 2) → ℝ
  | [], _, _ => 1
  | i :: P, N, z =>
    legSum N fun j => C * gap α (z i) (z j) * edges α C P (N.erase j) z

theorem edges_nonneg (α : ℝ) (hC : 0 ≤ C) (P N : List I) (z : I → Point 2) :
    0 ≤ edges α C P N z := by
  induction P generalizing N with
  | nil => exact zero_le_one
  | cons i P ih =>
    rw [edges]
    exact legSum_nonneg fun _ _ => mul_nonneg (mul_nonneg hC
      (zero_le_one.trans (gap_one ..))) (ih _)

theorem edges_eq (α C : ℝ) (P N : List I) {z w : I → Point 2}
    (h : ∀ i, i ∈ P ∨ i ∈ N → z i = w i) : edges α C P N z = edges α C P N w := by
  induction P generalizing N with
  | nil => rfl
  | cons i P ih =>
    rw [edges,edges]
    refine legSum_congr fun j hj => ?_
    rw [h i (Or.inl List.mem_cons_self),h j (Or.inr hj),
      ih (N.erase j) (fun k hk => h k
        (hk.imp (List.mem_cons_of_mem i) (fun hm => List.erase_subset hm)))]

theorem edges_bound {ν : Thermal.Bond.State} (hν : Thermal.Length.Return.Active ν)
    {b : ℝ} (hb : 0 ≤ b) (z : I → Point 2) (x : I → Site) (P N : List I)
    (h : ∀ i ∈ P, ∀ j ∈ N, b*b*twoPoint ν (x i-x j) ≤ C * gap α (z i) (z j)) :
    b^(P.length + N.length) * corr ν (labels (P.map x) / labels (N.map x)) ≤
      edges α C P N z := by
  induction P generalizing N with
  | nil =>
    cases N with
    | nil => simp [edges]
    | cons j N =>
      have hv := hν.corr_leg (labels ((j::N).map x)) 1 (x j) (N.map x) [] (by
        rw [div_one,List.map_cons,labels_cons,labels_nil,div_one])
      rw [NonGaussian.Dipole.corr_one,mul_one,legSum_nil] at hv
      simp only [List.map_nil,labels_nil,one_div,NonGaussian.Dipole.corr_inv,edges]
      exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hb _) hv).trans zero_le_one
  | cons i P ih =>
    let p := labels ((i::P).map x) / labels (N.map x)
    have hx := hν.corr_leg p 1 (x i) (P.map x) (N.map x) (div_one _)
    rw [NonGaussian.Dipole.corr_one,mul_one,legSum_map] at hx
    refine (mul_le_mul_of_nonneg_left hx (pow_nonneg hb _)).trans ?_
    rw [← legSum_mul,edges]
    refine legSum_mono fun j hj => ?_
    have hn := ih (N.erase j)
      (fun a ha k hk => h a (List.mem_cons_of_mem i ha) k (List.erase_subset hk))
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
    have hd := h i List.mem_cons_self j hj
    have hp := mul_nonneg (mul_nonneg hb hb) (hν.twoPoint_nonneg (x i-x j))
    rw [hf,one_mul,hν.corr_dipole,← hl,pow_add]
    refine (le_of_eq ?_).trans (mul_le_mul hd hn
      (mul_nonneg (pow_nonneg hb _) (hν.corr_nonneg _)) (hp.trans hd))
    ring

end Pairing

variable [Fintype I]

def major (α C : ℝ) (q : I → Bool) : (I → Point 2) → ℝ := by
  classical
  exact edges α C (Finset.univ.filter (fun i => q i = true)).toList
    (Finset.univ.filter (fun i => ¬q i = true)).toList

theorem major_bound {ν : Thermal.Bond.State} (hν : Thermal.Length.Return.Active ν)
    {b : ℝ} (hb : 0 ≤ b) (z : I → Point 2) (x : I → Site)
    (h : ∀ i j, i ≠ j → b*b*twoPoint ν (x i-x j) ≤ C * gap α (z i) (z j))
    (q : I → Bool) :
    b ^ Fintype.card I * corr ν (charge q x) ≤ major α C q z := by
  classical
  let P := Finset.univ.filter fun i => q i = true
  let N := Finset.univ.filter fun i => ¬q i = true
  have he : charge q x = labels (P.toList.map x) / labels (N.toList.map x) := by
    simp only [charge,P,N,Finset.prod_ite,labels,List.map_map,Finset.prod_map_toList,
      Function.comp_def,div_eq_mul_inv,Finset.prod_inv_distrib]
  have hl : P.toList.length + N.toList.length = Fintype.card I := by
    rw [Finset.length_toList,Finset.length_toList]
    exact Finset.card_filter_add_card_filter_not ..
  rw [he,← hl]
  exact edges_bound hν hb z x P.toList N.toList (fun i hi j hj => h i j fun hij =>
    (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
      (hij ▸ (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2))

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
