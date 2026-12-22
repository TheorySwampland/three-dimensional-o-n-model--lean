module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe.Enclosure

/-! Partition the marked block without changing the row of continuations. At the smaller scale only the enlargement around each new lower corner needs to be clean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open Filter MeasureTheory Threshold Bridge Bridge.Prediction Encounter
open Probe (points_in lifted_points)
open NearLeg (width width_pos)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site}
  {q : ↥Λ → ℝ} {T Y : Finset ↥Λ} {i j B : ℕ} {o : Site} {ρ : ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ

theorem partition_vertices (h0 : (0:Site) ∈ Λ) (hi : j ≤ i) (hy : points Y = block o i)
    (f : ↥Λ → ℝ) :
    (∑ y ∈ Y, f y) = ∑ u : Fin 3 → Fin (2^j),
      ∑ y ∈ observedSites Λ (cell o (2^(i-j)) u), f y := by
  have he : 2^j*2^(i-j) = (2:ℕ)^i := by rw [← pow_add,Nat.add_sub_of_le hi]
  rw [← points_sum h0 Y,hy,block,← he,← partition _ _ (by exact Nat.one_le_pow _ _ (by decide) : 1 ≤ (2:ℕ)^(i-j))]
  apply Finset.sum_congr rfl
  intro u _
  have ht : cell o (2^(i-j)) u ⊆ points Y := by
    rw [hy,block,← he]
    exact child_cube_subset ..
  have hs : cell o (2^(i-j)) u ⊆ Λ := fun _ hz => points_mem (ht hz)
  rw [← points_sum h0 (observedSites Λ _),lifted_points hs]

theorem partition_marks (h0 : (0:Site) ∈ Λ) (hi : j ≤ i) (hy : points Y = block o i)
    (a : ↥Λ) (T : Finset ↥Λ) (q : ↥Λ → ℝ) :
    Trial.markMass G q a T Y = ∑ u : Fin 3 → Fin (2^j),
      Trial.markMass G q a T (observedSites Λ (cell o (2^(i-j)) u)) := by
  unfold Trial.markMass
  rw [Finset.sum_comm (s := Finset.univ)]
  exact Finset.sum_congr rfl fun _ _ => partition_vertices h0 hi hy _

def Protected (q : ↥Λ → ℝ) (Y : Finset ↥Λ) (R : ℕ) : Prop :=
  ∀ z ∈ points Y, region z R ⊆ Λ ∧ ∀ y : ↥Λ, y.val ∈ region z R → q y = 1

theorem protected_piece (hν : IsFreeBoundaryState betaChi ν) (hb : Shrink ν B)
    (hq : 0 ≤ q) (hy : Protected q Y (B*2^i)) (hs : block o i ⊆ points Y) :
    Pristine ν q (observedSites Λ (block o i)) := by
  have hp : o ∈ block o i := mem_cube.mpr fun k => ⟨le_rfl,by simp⟩
  obtain ⟨hΛ,hi⟩ := hy o (hs hp)
  refine hb.pristine hν (by positivity) hΛ hq (fun z hz => hi z (mem_region.mpr hz)) ?_
  intro y hy'
  have hu := (mem_observedSites _ _ _).mp hy'
  rw [Critical.mem_box_norm,Nat.cast_pow,Nat.cast_two,← dist_eq_norm]
  exact (block_dist hp hu).le

theorem partition_bound (hν : IsFreeBoundaryState betaChi ν)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hb : Shrink ν B) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Λ : Finset Site} {q : ↥Λ → ℝ} {T Y : Finset ↥Λ} {o i},
      (0:Site) ∈ Λ → 0 ≤ q → q ≤ 1 → j ≤ i → points Y = block o i →
      Protected q Y (B*2^(i-j)) →
      (∀ b ∈ T, ∀ y ∈ Y, (2:ℝ)^(i-j) ≤ dist b.val y.val) → ∀ a : ↥Λ,
        Trial.markMass (freeGraph betaChi_pos.le Λ) q a T Y ≤
          C * T.card * width ν ρ i * ∑ y ∈ Y, response (freeGraph betaChi_pos.le Λ) q a y := by
  obtain ⟨M,hm,he⟩ := far_sum hν hρ hρ'
  refine ⟨M*((2:ℝ)^j)^ρ,by positivity,?_⟩
  intro Ω p A D u n h0 hp hu hi hd hpr hs a
  rw [partition_marks h0 hi hd,partition_vertices h0 hi hd,Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  let t := child u (2^(n-j)) z
  have hsub : block t (n-j) ⊆ points D := by
    rw [hd,block,block,show (2:ℕ)^n = 2^j * 2^(n-j) by rw [← pow_add,Nat.add_sub_of_le hi]]
    exact child_cube_subset ..
  have hΩ : block t (n-j) ⊆ Ω := fun _ hz => points_mem (hsub hz)
  have hgeom := protected_piece hν hb hp hpr hsub
  have hfar (b) (ht : b ∈ A) (y : ↥Ω) (hy : y ∈ observedSites Ω (block t (n-j))) :=
    hs b ht y ((points_in D).mp (hsub ((mem_observedSites _ _ _).mp hy)))
  refine (he h0 hp hu hgeom (lifted_points hΩ) hfar a).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => response_nonneg _ _ _ _)
  exact (mul_le_mul_of_nonneg_left (width_shift hν hρ n j)
    (show 0 ≤ M * A.card by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end
