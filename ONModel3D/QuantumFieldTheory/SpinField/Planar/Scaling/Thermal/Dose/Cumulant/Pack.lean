module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Neighbor

/-! Merging two clusters. The worst possible trial union has at most
twice the cutoff size. A sufficiently small initial separation forces
its diameter below the K-th neighbor radius of one of its labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant

open Finset Forest
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {I : Type} [DecidableEq I] {K : ℕ} {R B η : ℝ} {i j : I}
  {x : I → LatticeBond} {r : I → ℝ} {S T : Finset I}

/-- The nominal diameter of a singleton is zero. Distinct labels at
equal positions are still separated by the microscopic cutoff. -/
def distance (x : I → LatticeBond) (i j : I) : ℝ :=
  if i = j then 0 else gap (x i) (x j)

theorem distance_comm (x : I → LatticeBond) (i j : I) :
    distance x i j = distance x j i := by
  by_cases h : i = j
  · rw [h]
  · simp [distance,h,Ne.symm h,gap_comm (x i)]

theorem distance_triangle (x : I → LatticeBond) (i j k : I) :
    distance x i j ≤ distance x i k + distance x j k := by
  by_cases hik : i = k
  · subst k
    rw [distance_comm x i j]
    simp [distance]
  by_cases hjk : j = k
  · subst k
    simp [distance]
  rw [distance,distance,distance,ite_eq_right hik,ite_eq_right hjk]
  split_ifs
  · exact add_nonneg (gap_pos ..).le (gap_pos ..).le
  · exact gap_triangle ..

/-- A diameter estimate formulated for any upper bound on the radii
so that the bound is inherited when passing to a union. -/
def Packed (B η : ℝ) (x : I → LatticeBond) (r : I → ℝ) (S : Finset I) : Prop :=
  ∀ L : ℝ, (∀ i ∈ S, r i ≤ L) → ∀ i ∈ S, ∀ j ∈ S,
    distance x i j ≤ (B+2)^S.card * η * L

def Touch (B η : ℝ) (x : I → LatticeBond) (r : I → ℝ) (S : Finset I) (i j : I) : Prop :=
  gap (x i) (x j) ≤ η * r i ∨
    ∃ u ∈ S, ∃ v ∈ S, gap (x i) (x j) ≤ B * distance x u v

theorem Packed.card [Fintype I] (hr : Near R K x r) (hB : 1 ≤ B)
    (hη : 0 < η) (ht : (B+2)^(2*K) * η < 1) (hs : Packed B η x r S) (h : S.card ≤ 2*K) :
    S.card ≤ K := by
  rcases S.eq_empty_or_nonempty with rfl | hn
  · simp
  obtain ⟨i,hi,hm⟩ := exists_max_image S r hn
  refine (hr.2 i).2 S hi fun j hj hij => ?_
  rw [← show distance x i j = gap (x i) (x j) from ite_eq_right hij]
  refine (hs _ hm _ hi _ hj).trans_lt ?_
  have hp := pow_le_pow_right₀ (by linarith only [hB] : 1 ≤ B+2) h
  exact mul_lt_of_lt_one_left (hr.1 i).1
    ((mul_le_mul_of_nonneg_right hp hη.le).trans_lt ht)

theorem Packed.merge (hr : ∀ i, 0 < r i) (hB : 1 ≤ B) (hη : 0 < η)
    (hs : Packed B η x r S) (ht : Packed B η x r T) (hd : Disjoint S T)
    (hi : i ∈ S) (hj : j ∈ T) (hh : Touch B η x r S i j) :
    Packed B η x r (S ∪ T) := by
  intro L hL
  have hsL := fun i hi => hL i (mem_union_left _ hi)
  have htL := fun i hi => hL i (mem_union_right _ hi)
  have hp := (hr i).trans_le (hsL i hi)
  have hb : 1 ≤ B+2 := by linarith only [hB]
  have hn : (S ∪ T).card = S.card + T.card := card_union_of_disjoint hd
  have hS := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
  have hT := card_pos.mpr (show T.Nonempty from ⟨j,hj⟩)
  let n := (S ∪ T).card - 1
  let D := (B+2)^n * η * L
  have bound {A : Finset I} (ha : Packed B η x r A) (hle : A.card ≤ n)
      (h : ∀ u ∈ A, r u ≤ L) (u : I) (hu : u ∈ A) (v : I) (hv : v ∈ A) :
      distance x u v ≤ D :=
    (ha L h u hu v hv).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hle) hη.le) hp.le)
  have hs' := bound hs (by unfold n; omega) hsL
  have ht' := bound ht (by unfold n; omega) htL
  have hd0 : 0 < D := by unfold D; positivity
  have hij : distance x i j ≤ B * D := by
    rw [distance, ite_eq_right (show i ≠ j from fun h => disjoint_left.mp hd hi (h.symm ▸ hj))]
    rcases hh with hh | ⟨u,hu,v,hv,hh⟩
    · exact hh.trans ((mul_le_mul_of_nonneg_left (hsL i hi) hη.le).trans
        ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hη.le
          (one_le_pow₀ hb)) hp.le).trans (le_mul_of_one_le_left hd0.le hB)))
    · exact hh.trans (mul_le_mul_of_nonneg_left (hs' _ hu _ hv) (zero_le_one.trans hB))
  have bridge (u : I) (hu : u ∈ S) (v : I) (hv : v ∈ T) :
      distance x u v ≤ (B+2)*D := by
    have h1 := distance_triangle x u v i
    have h2 := distance_triangle x v i j
    linarith only [h1,h2,hij,hs' _ hu _ hi,ht' _ hv _ hj]
  have he : (B+2)^(S ∪ T).card * η * L = (B+2)*D := by
    rw [show (S ∪ T).card = n+1 by unfold n; omega, pow_succ']
    unfold D
    ring
  rw [he]
  have hD := le_mul_of_one_le_left hd0.le hb
  intro u hu v hv
  rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
  · exact (hs' _ hu _ hv).trans hD
  · exact bridge _ hu _ hv
  · rw [distance_comm]
    exact bridge _ hv _ hu
  · exact (ht' _ hu _ hv).trans hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant
end
