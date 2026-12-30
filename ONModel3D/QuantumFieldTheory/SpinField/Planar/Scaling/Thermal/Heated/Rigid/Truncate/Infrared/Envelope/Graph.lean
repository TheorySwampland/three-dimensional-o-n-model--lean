module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Edge

/-! A Wick bound for balanced graph charges with a prescribed cost for each pair of legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Envelope

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open QFTInfra.Foundation
open Uniqueness.Rank.Radial.Angular
open NonGaussian.Bridge.Arm
open Reheat.Reconstruction (Balanced)
open Uniqueness.Rank.Radial.Angular.Lattice (gap gap_one)
open Response (major edges)
open scoped Topology

variable {α C u : ℝ} {n r R : ℕ} {q : Fin n → Bool}

variable {V E : Type} [Fintype V] [Fintype E] (G : NonGaussian.Bridge.Graph V E)

def signed (q : Fin n → Bool) (x : Fin n → V) : Charge V :=
  ∏ i, if q i then evaluation (x i) else (evaluation (x i))⁻¹

theorem graph_edges {I : Type} [eqI : DecidableEq I] (hu : 0 ≤ u) (z : I → Point 2) (x : I → V)
    (P N : List I) (he : P.length = N.length)
    (h : ∀ i ∈ P, ∀ j ∈ N,
      u^2 * fourier G.charge G.coupling (evaluation (x i) / evaluation (x j)) ≤
        C * gap α (z i) (z j)) :
    u^(P.length + N.length) * fourier G.charge G.coupling
      (labels (P.map x) / labels (N.map x)) ≤ edges α C P N z := by
  induction P generalizing N with
  | nil =>
    have : N = [] := List.length_eq_zero_iff.mp he.symm
    subst N
    simp [edges,XY.fourier_one]
  | cons i P ih =>
    let p := labels ((i::P).map x) / labels (N.map x)
    have hp := fourier_leg G G.nonneg p 1 (x i) (P.map x) (N.map x) (div_one _)
    rw [XY.fourier_one,mul_one,legSum_map] at hp
    refine (mul_le_mul_of_nonneg_left hp (pow_nonneg hu _)).trans ?_
    rw [← legSum_mul,edges]
    refine legSum_mono fun j hj => ?_
    have hN := List.length_erase_of_mem hj
    rw [List.length_cons] at he
    have hm := ih (N.erase j) (by omega)
      (fun a ha k hk => h a (List.mem_cons_of_mem i ha) k (List.erase_subset hk))
    have hn : labels (N.map x) = evaluation (x j) * labels ((N.erase j).map x) := by
      simpa only [labels,List.map_map,Function.comp_def] using
        (List.prod_map_erase (fun v => evaluation (x v)) hj).symm
    have hf : p * evaluation (x j) / evaluation (x i) =
        labels (P.map x) / labels ((N.erase j).map x) := by
      unfold p
      rw [List.map_cons,labels_cons,hn]
      apply Additive.ofMul.injective
      simp only [ofMul_mul,ofMul_div]
      abel
    have hl : P.length + (N.erase j).length + 2 = (i::P).length + N.length := by
      rw [List.length_cons]
      omega
    have hd := h i List.mem_cons_self j hj
    rw [hf,one_mul,← hl,pow_add]
    refine (le_of_eq ?_).trans (mul_le_mul hd hm
      (mul_nonneg (pow_nonneg hu _) (fourier_nonneg _ G.nonneg _))
      ((mul_nonneg (sq_nonneg _) (fourier_nonneg _ G.nonneg _)).trans hd))
    ring

theorem graph_major (hu : 0 ≤ u) (z : Config 2 n) (x : Fin n → V) (hq : Balanced q)
    (h : ∀ i j, i ≠ j →
      u^2 * fourier G.charge G.coupling (evaluation (x i) / evaluation (x j)) ≤
        C * gap α (z i) (z j)) :
    u^n * fourier G.charge G.coupling (signed q x) ≤ major α C q z := by
  classical
  let P := Finset.univ.filter fun i => q i = true
  let N := Finset.univ.filter fun i => ¬q i = true
  have he : signed q x = labels (P.toList.map x) / labels (N.toList.map x) := by
    simp only [signed,P,N,Finset.prod_ite,labels,List.map_map,Finset.prod_map_toList,
      Function.comp_def,div_eq_mul_inv,Finset.prod_inv_distrib]
  have hl : P.toList.length + N.toList.length = n := by
    rw [Finset.length_toList,Finset.length_toList]
    exact (Finset.card_filter_add_card_filter_not ..).trans (Fintype.card_fin n)
  have hp := graph_edges G (eqI := Classical.typeDecidableEq _) hu z x P.toList N.toList
    (by rw [Finset.length_toList,Finset.length_toList]; exact hq)
    (α := α) (C := C) (fun i hi j hj => h i j fun hij =>
      (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
        (hij ▸ (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2))
  rw [hl,← he] at hp
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Envelope
end
