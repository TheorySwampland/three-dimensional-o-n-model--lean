module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Area
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Pressure
import ONModel3D.StatisticalMechanics.Stiffness.Local.Ball
import ONModel3D.StatisticalMechanics.Translation
import Mathlib.Tactic.Linarith

/-! Many large steps in few layers force many well separated large
steps in one layer. The centers of the steps repeat a bounded number of
times, so counting the lattice points of a box is enough. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Finset Meet Meet.Sparse StatisticalMechanics
open scoped Classical

namespace Area

private theorem near_card (z : Site) (Z : Finset Site) (s : ℕ) :
    (Z.filter fun w => dist w z ≤ s).card ≤ (2*s+1)^3 := by
  rw [← PhaseDiagram.Pressure.box_card s]
  refine card_le_card_of_injOn (fun w => w-z) (fun w hw => ?_) fun x _ y _ h => sub_left_injective h
  refine mem_coe.mpr ((Stiffness.Local.mem_box_iff _ _).mpr ?_)
  rw [dist_zero_right,← dist_eq_norm]
  exact (mem_filter.mp hw).2

private theorem union_mass {X : Type*} (R : Finset ℕ) (B : ℕ → Finset X) (f : X → ℝ)
    (hf : ∀ j ∈ R, ∀ x ∈ B j, 0 ≤ f x) :
    ∑ x ∈ R.biUnion B, f x ≤ ∑ j ∈ R, ∑ x ∈ B j, f x := by
  have h (x) (hx : x ∈ R.biUnion B) : f x ≤ ∑ j ∈ R, if x ∈ B j then f x else 0 := by
    obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
    refine (ite_eq_left hxj).symm.le.trans (single_le_sum (f := fun j => if x ∈ B j then f x else 0)
      (fun i _ => ?_) hj)
    split_ifs
    · exact hf j hj x hxj
    · exact le_rfl
  refine (sum_le_sum h).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  rw [sum_ite_mem]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun x hx _ => hf j hj x hx

/-- A large finite set of sites contains a separated set of given size. -/
theorem select (Z : Finset Site) (s k : ℕ) (h : k*(2*s+1)^3 ≤ Z.card) :
    ∃ P ⊆ Z, P.card = k ∧ (P : Set Site).Pairwise fun x y => (s:ℝ) ≤ dist x y := by
  let U := Z.powerset.filter fun P : Finset Site => (P : Set Site).Pairwise fun x y => (s:ℝ) < dist x y
  have hU : U.Nonempty := ⟨∅,mem_filter.mpr ⟨empty_mem_powerset Z,by simp⟩⟩
  obtain ⟨P,hP,hmax⟩ := U.exists_max_image card hU
  obtain ⟨hPZ,hPs⟩ := mem_filter.mp hP
  rw [mem_powerset] at hPZ
  have hcover : Z ⊆ P.biUnion fun z => Z.filter fun w => dist w z ≤ s := by
    intro w hw
    by_contra hn
    have hf (z : Site) (hz : z ∈ P) : (s:ℝ) < dist w z := by
      refine lt_of_not_ge fun hd => hn ?_
      exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hw,hd⟩⟩
    have hwP : w ∉ P := fun hz => by
      have := hf w hz
      rw [dist_self] at this
      exact this.not_ge (Nat.cast_nonneg s)
    have hi : insert w P ∈ U := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hw hPZ),?_⟩
      intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact (hxy rfl).elim
      · exact hf y hy'
      · rw [dist_comm]
        exact hf x hx'
      · exact hPs hx' hy' hxy
    have := hmax _ hi
    rw [card_insert_of_notMem hwP] at this
    omega
  have hcard : Z.card ≤ P.card*(2*s+1)^3 := (card_le_card hcover).trans
    (card_biUnion_le_card_mul _ _ _ fun z _ => near_card z Z s)
  have hk : k ≤ P.card := Nat.le_of_mul_le_mul_right (h.trans hcard) (by positivity)
  obtain ⟨T,hT,hTc⟩ := exists_subset_card_eq hk
  exact ⟨T,hT.trans hPZ,hTc,fun x hx y hy hxy => (hPs (hT hx) (hT hy) hxy).le⟩

/-- Some layer j has k separated centers of steps above u. -/
def scattered (F : History) (u : ℝ) (J : ℕ → ℕ) (z : ℕ → Site) (s k j : ℕ) : Finset F.law.Ω :=
  F.law.atoms.filter fun x => ∃ P : Finset Site, P.card = k ∧
    (P : Set Site).Pairwise (fun x y => (s:ℝ) ≤ dist x y) ∧
    ∀ w ∈ P, ∃ i < F.length, J i = j ∧ z i = w ∧ ¬ (F.step i).good u x

theorem crowded_subset {F : History} {u : ℝ} {J : ℕ → ℕ} {z : ℕ → Site} {K m s k N : ℕ}
    (hJ : ∀ i < F.length, J i ≤ K)
    (hm : ∀ j w, ((range F.length).filter fun i => J i = j ∧ z i = w).card ≤ m)
    (hN : (K+1)*(m*(k*(2*s+1)^3)) ≤ N) :
    crowded F u N ⊆ (range (K+1)).biUnion (scattered F u J z s k) := by
  intro x hx
  obtain ⟨ha,hc⟩ := mem_filter.mp hx
  let B := (range F.length).filter fun i => ¬ (F.step i).good u x
  let Z (j : ℕ) := (B.filter fun i => J i = j).image z
  have hB : ∃ j ∈ range (K+1), k*(2*s+1)^3 ≤ (Z j).card := by
    by_contra hn
    push Not at hn
    have h₁ (j : ℕ) (hj : j ∈ range (K+1)) : (B.filter fun i => J i = j).card ≤
        m*(k*(2*s+1)^3) := by
      refine (card_le_mul_card_image (f := z) (B.filter fun i => J i = j) m fun w _ => ?_).trans
        (Nat.mul_le_mul_left m (hn j hj).le)
      refine (card_le_card fun i hi => ?_).trans (hm j w)
      obtain ⟨hi,hw⟩ := mem_filter.mp hi
      obtain ⟨hi,hj⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,hj,hw⟩
    have h₂ : B.card ≤ (range (K+1)).card*(m*(k*(2*s+1)^3)) := by
      rw [card_eq_sum_card_fiberwise (f := J) (t := range (K+1)) fun i hi =>
        mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (hJ i (mem_range.mp (mem_filter.mp hi).1))))]
      exact (sum_le_sum h₁).trans_eq (by rw [sum_const,smul_eq_mul])
    rw [card_range] at h₂
    exact hc.not_ge (h₂.trans hN)
  obtain ⟨j,hj,hz⟩ := hB
  obtain ⟨P,hP,hk,hs⟩ := select (Z j) s k hz
  refine mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨ha,P,hk,hs,fun w hw => ?_⟩⟩
  obtain ⟨i,hi,he⟩ := mem_image.mp (hP hw)
  obtain ⟨hi,hij⟩ := mem_filter.mp hi
  exact ⟨i,mem_range.mp (mem_filter.mp hi).1,hij,he,(mem_filter.mp hi).2⟩

theorem crowded_mass {F : History} {u c : ℝ} {J : ℕ → ℕ} {z : ℕ → Site} {K m s k N : ℕ}
    (hJ : ∀ i < F.length, J i ≤ K)
    (hm : ∀ j w, ((range F.length).filter fun i => J i = j ∧ z i = w).card ≤ m)
    (hN : (K+1)*(m*(k*(2*s+1)^3)) ≤ N)
    (hc : ∀ j ≤ K, ∑ x ∈ scattered F u J z s k j, (F.law.p x + F.law.q x) ≤ c) :
    ∑ x ∈ crowded F u N, (F.law.p x + F.law.q x) ≤ (K+1)*c := by
  have hn (x : F.law.Ω) (hx : x ∈ F.law.atoms) : 0 ≤ F.law.p x + F.law.q x :=
    add_nonneg (F.law.left x hx) (F.law.right x hx)
  have hs (j : ℕ) : scattered F u J z s k j ⊆ F.law.atoms := filter_subset _ _
  refine (sum_le_sum_of_subset_of_nonneg (crowded_subset hJ hm hN) fun x hx _ => ?_).trans ?_
  · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    exact hn x (hs j hj)
  refine (union_mass _ _ _ fun j _ x hx => hn x (hs j hx)).trans ?_
  refine (sum_le_sum fun j hj => hc j (Nat.lt_succ_iff.mp (mem_range.mp hj))).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  rfl

end Area

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
